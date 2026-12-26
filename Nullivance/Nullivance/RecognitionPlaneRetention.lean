import Nullivance.RecognitionPlaneBudget

/-! DR-0201. Full retention checks even the successor after the final read. -/
namespace Nullivance.Recognition.Destructive.Plane
noncomputable section

variable (r : Config)

def Apart : {k : Nat} → Policy Bool ℝ k → Point → Point → Prop
  | _, .stop _, s, z => s ≠ z
  | _, .ask q c, s, z => s ≠ z ∧ ∀ y, allows r s q y → allows r z q y →
      ∀ t w, Next r s q t → Next r z q w → Apart (c y) t w

def Retains {k} (t : Policy Bool ℝ k) :=
  ∀ s z, prior r s → prior r z → s ≠ z → Apart r t s z

def Strong (k : Nat) := ∃ t : Policy Bool ℝ k, SafeQ r t ∧ Retains r t

theorem incompatible {k} (t : Policy Bool ℝ k) (s : Point) :
    ¬ (Robust r t s True ∧ Robust r t s False) := by
  induction t generalizing s with
  | stop =>
    rintro ⟨a,b⟩
    exact b.mp (a.mpr trivial)
  | ask q c ih =>
    rintro ⟨a,b⟩
    have e : allows r s q (s q).val := by simp [allows,r.obs]
    exact ih _ _ ⟨a _ e _ (total r s q),b _ e _ (total r s q)⟩

/-- A winning tree cannot merge opposite original labels at any common prefix. -/
theorem label_intact {k} {t : Policy Bool ℝ k} {s z : Point}
    (a : Robust r t s True) (b : Robust r t z False) : Apart r t s z := by
  have ne : s ≠ z := by
    rintro rfl
    exact incompatible r t s ⟨a,b⟩
  induction t generalizing s z with
  | stop => exact ne
  | ask q c ih =>
    refine ⟨ne,?_⟩
    intro y l v t w ht hw
    have h := a y l t ht
    have g := b y v w hw
    apply ih y h g
    rintro rfl
    exact incompatible r _ _ ⟨h,g⟩

theorem deterministic (p : r.ρ = 0) {s q t} (h : Next r s q t) :
    t = nominal s q := by
  funext i
  apply Subtype.ext
  have e := h i
  rw [p] at e
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm e (abs_nonneg _)))

theorem noiseless (p : r.ρ = 0) {k} (t : Policy Bool ℝ k) {s z : Point}
    (ne : s ≠ z) : Apart r t s z := by
  induction t generalizing s z with
  | stop => exact ne
  | ask q c ih =>
    refine ⟨ne,?_⟩
    intro y _ _ v w hv hw
    apply ih
    rw [deterministic r p hv,deterministic r p hw]
    exact fun e => ne ((plane_bijective q).1 e)

theorem apart_ne {k} {t : Policy Bool ℝ k} {s z}
    (h : Apart r t s z) : s ≠ z := by
  cases t with
  | stop => exact h
  | ask => exact h.1

theorem gain_bound (x : V) : x.val ≤ (gain x).val := by
  have a := x.property.1
  have b := x.property.2
  exact le_min (by linarith) (by linarith)

/-- Hide the perturbation in the port not queried at the root. -/
theorem collision (p : 0 < r.ρ) (d : r.δ.val < 1/2) (q : Bool) :
    ∃ s z, prior r s ∧ prior r z ∧ s ≠ z ∧
      allows r s q 0 ∧ allows r z q 0 ∧ Next r s q (nominal z q) := by
  let m := max r.δ.val (1/2 - r.ρ)
  have dl : r.δ.val ≤ m := le_max_left _ _
  have ml : 1/2 - r.ρ ≤ m := le_max_right _ _
  have mh : m < 1/2 := max_lt d (by linarith)
  let v : V := ⟨m,le_trans r.pos.le dl,mh.le⟩
  let s : Point := fun i => if i = q then zero else v
  let z : Point := fun i => if i = q then zero else top
  refine ⟨s,z,?_,?_,?_,?_,?_,?_⟩
  · intro i; unfold s; split
    · exact Or.inl rfl
    · exact Or.inr dl
  · intro i; unfold z; split
    · exact Or.inl rfl
    · exact Or.inr d.le
  · intro e
    have g := congrFun e (!q)
    simp only [s,z,Bool.not_eq_self,if_false] at g
    exact mh.ne (congrArg Subtype.val g)
  · simp [s,zero,allows,r.obs]
  · simp [z,zero,allows,r.obs]
  · intro i
    simp only [nominal,z,s]
    split
    · simpa using r.proc
    · have a : m ≤ (gain v).val := gain_bound v
      have b : (1:ℝ)/2 ≤ (gain top).val := gain_bound top
      exact abs_le.mpr ⟨by linarith [(gain v).property.2],
        by linarith [(gain top).property.2]⟩

theorem restriction {k} {t : Policy Bool ℝ k} (h : SafeQ r t) (g : Retains r t) :
    r.ρ = 0 ∨ r.δ.val = 1/2 := by
  by_contra! bad
  cases t with
  | stop b =>
    have v : SafeQ r (.stop (k := 0) b) := fun s hs => h s hs
    obtain ⟨i,j,l,u,_⟩ := necessary r v
    omega
  | ask q c =>
    obtain ⟨s,z,hs,hz,ne,a,b,e⟩ := collision r
      (lt_of_le_of_ne r.proc (Ne.symm bad.1)) (lt_of_le_of_ne r.δ.property.2 bad.2) q
    exact apart_ne r ((g s z hs hz ne).2 0 a b _ _ e (total r z q)) rfl

theorem early (d : r.δ.val = 1/2) {k} (w : Window r k) : Clear r 0 ∧ Clear r 1 := by
  obtain ⟨i,(_|j),l,_,_,g⟩ := w
  · omega
  unfold Clear at g
  rw [high_eq] at g
  have o := r.obs
  have p := r.proc
  have cap := (gain (high r j)).property.2
  have h : (low r (j+1)).val + 2*r.ε < 1/2-r.ρ := by
    rcases lt_max_iff.mp g with e|e <;> linarith
  have lo : r.ρ ≤ (low r (j+1)).val := by
    have bd := (low r (j+1)).property.1
    rw [low_eq]
    exact le_min (by linarith) (by linarith [(gain (low r j)).property.1])
  have z : (gain (low r 0)).val = 0 := by norm_num [low,zero,gain]
  have v : (gain (high r 0)).val = 1/2 := by norm_num [high,gain,d]
  constructor
  · change 0 + 2*r.ε < r.δ.val
    linarith
  · unfold Clear
    rw [high_eq,low_eq,z,v]
    exact lt_of_lt_of_le (by linarith [min_le_right (1/2:ℝ) (0+r.ρ)])
      (le_max_right _ (1/2-r.ρ))

theorem binary (d : r.δ.val = 1/2) {s z : Point} (hs : prior r s) (hz : prior r z)
    (i : Bool) (e : (s i).val ≠ 0 ↔ (z i).val ≠ 0) : s i = z i := by
  apply Subtype.ext
  rcases hs i with a|a <;> rcases hz i with b|b
  · exact a.trans b.symm
  · exact False.elim ((e.mpr (ne_of_gt (r.pos.trans_le b))) a)
  · exact False.elim ((e.mp (ne_of_gt (r.pos.trans_le a))) b)
  · linarith [(s i).property.2,(z i).property.2]

theorem two_reads (d : r.δ.val = 1/2) (g : Clear r 0) (v : Clear r 1)
    (k : Nat) : Retains r (strategy r 0 1 (k+2) 0) := by
  intro s z hs hz ne
  rw [strategy,if_pos rfl]
  refine ⟨ne,?_⟩
  intro y l h t w a b
  have e := binary r d hs hz true
    ((read_ok r (initial r s hs true) g l).symm.trans (read_ok r (initial r z hz true) g h))
  have diff : s false ≠ z false := by
    intro he
    exact ne (by funext i; cases i <;> assumption)
  have st := tracks_step r (initial r s hs false) (z := t true) (a true)
  have zw := tracks_step r (initial r z hz false) (z := w true) (b true)
  have dis : ∀ y, allows r t true y → allows r w true y → False := by
    intro u l₁ l₂
    exact diff (binary r d hs hz false ((read_ok r st v l₁).symm.trans (read_ok r zw v l₂)))
  have tw : t ≠ w := by
    rintro rfl
    have ok : allows r t true (t true).val := by simp [allows,r.obs]
    exact dis _ ok ok
  dsimp only
  split
  · rw [finish,if_pos rfl]
    exact ⟨tw,fun u l₁ l₂ => False.elim (dis u l₁ l₂)⟩
  · exact tw

theorem strong_iff (k : Nat) :
    Strong r k ↔ Window r k ∧ (r.ρ = 0 ∨ r.δ.val = 1/2) := by
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨necessary r h,restriction r h g⟩
  · rintro ⟨w,p|d⟩
    · obtain ⟨t,h⟩ := (exact_budget r k).mpr w
      exact ⟨t,h,fun _ _ _ _ ne => noiseless r p t ne⟩
    · obtain ⟨g,v⟩ := early r d w
      obtain ⟨i,j,l,m,_⟩ := w
      obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
      rw [show k = n+2 by omega]
      refine ⟨strategy r 0 1 (n+2) 0,?_,two_reads r d g v n⟩
      intro s hs
      have a := strategy_ok r 0 1 (n+2) 0 g v le_rfl (by decide) (by omega) s _ _
        (initial r s hs false) (initial r s hs true)
      simp only [ne_eq,not_not] at a
      rw [target_iff]
      exact a

end
end Nullivance.Recognition.Destructive.Plane
