import Nullivance.RecognitionPlane

namespace Nullivance.Recognition.Destructive.Plane
noncomputable section

variable (r : Config)

def path (n : Nat) (p : Bool → Bool) : Point :=
  fun i => if p i then high r n else low r n

theorem legal (n : Nat) (p : Bool → Bool) (q : Bool) :
    Next r (path r n p) q (path r (n+1) (p ∘ port q)) := by
  intro i
  simp only [nominal,path,Function.comp_apply]
  split
  · exact high_path r n
  · exact low_path r n

theorem obscure {n : Nat} (g : ¬ Clear r n) (p : Bool → Bool) (q : Bool) :
    allows r (path r n p) q ((low r n).val + r.ε) := by
  have e : (low r n).val ≤ (high r n).val := ordered r n
  unfold Clear at g
  simp only [allows,path,abs_le]
  split <;> constructor <;> linarith [r.obs]

theorem pair {k n} {t : Policy Bool ℝ k} {p d : Bool → Bool}
    (a : Robust r t (path r n p) True) (b : Robust r t (path r n d) False) :
    ∃ j, n ≤ j ∧ j < n+k ∧ Clear r j := by
  induction t generalizing n p d with
  | stop => exact False.elim (b.mp (a.mpr trivial))
  | ask q c ih =>
    by_cases g : Clear r n
    · exact ⟨n,by omega,by omega,g⟩
    obtain ⟨j,l,u,h⟩ := ih _ (a _ (obscure r g p q) _ (legal r n p q))
      (b _ (obscure r g d q) _ (legal r n d q))
    exact ⟨j,by omega,by omega,h⟩

theorem trio {k n} {t : Policy Bool ℝ k} {p : Bool → Bool}
    (a : Robust r t (path r n p) True)
    (b : ∀ d : Bool, Robust r t (path r n (fun _ => d)) False) :
    ∃ i j, n ≤ i ∧ i < j ∧ j < n+k ∧ Clear r i ∧ Clear r j := by
  induction t generalizing n p with
  | stop => exact False.elim ((b false).mp (a.mpr trivial))
  | ask q c ih =>
    by_cases g : Clear r n
    · let y := (path r n p q).val
      have h : allows r (path r n p) q y := by
        unfold y allows
        simpa using r.obs
      have v : allows r (path r n (fun _ => p q)) q y := h
      obtain ⟨j,l,u,hj⟩ := pair r (a y h _ (legal r n p q))
        (b (p q) y v _ (legal r n (fun _ => p q) q))
      exact ⟨n,j,le_rfl,by omega,by omega,g,hj⟩
    · obtain ⟨i,j,l,w,u,hi,hj⟩ := ih _
        (a _ (obscure r g p q) _ (legal r n p q))
        (fun d => b d _ (obscure r g _ q) _ (legal r n (fun _ => d) q))
      exact ⟨i,j,by omega,w,by omega,hi,hj⟩

def Window (k : Nat) := ∃ i j : Nat, i < j ∧ j < k ∧ Clear r i ∧ Clear r j

theorem necessary {k} {t : Policy Bool ℝ k} (h : SafeQ r t) : Window r k := by
  have mem (p : Bool → Bool) : prior r (path r 0 p) := by
    intro i
    unfold path
    split
    · exact Or.inr le_rfl
    · exact Or.inl rfl
  have a := h _ (mem id)
  have b (d : Bool) : Robust r t (path r 0 (fun _ => d)) False := by
    have g := h _ (mem (fun _ => d))
    have e : ¬ target (path r 0 (fun _ => d)) := by
      rw [target_iff]
      exact fun v => v.2 v.1
    rw [eq_false e] at g
    exact g
  have yes : target (path r 0 id) := (target_iff _).mpr ⟨rfl,r.pos.ne'⟩
  rw [eq_true yes] at a
  obtain ⟨i,j,_,w,u,hi,hj⟩ := trio r a b
  exact ⟨i,j,w,by omega,hi,hj⟩

/-- The first useful query reads displacement; it exchanges the ports.
    Thus original intensity is now on the true port. -/
def finish (j : Nat) : (k : Nat) → Nat → Policy Bool ℝ k
  | 0, _ => .stop false
  | k+1, n =>
    if n = j then .ask true fun y => .stop (decide (y ≤ (low r j).val + r.ε))
    else .ask false fun _ => finish j k (n+1)

def strategy (i j : Nat) : (k : Nat) → Nat → Policy Bool ℝ k
  | 0, _ => .stop false
  | k+1, n =>
    if n = i then .ask true fun y =>
      if (low r i).val + r.ε < y then finish r j k (n+1) else .stop false
    else .ask false fun _ => strategy i j k (n+1)

theorem finish_ok (j k n : Nat) (hj : Clear r j) (l : n ≤ j) (u : j < n+k)
    (s : Point) (a : Prop) (h : Tracks r n (s true) a) :
    Robust r (finish r j k n) s (¬ a) := by
  induction k generalizing n s with
  | zero => omega
  | succ k ih =>
    rw [finish]
    split
    · next e =>
      subst n
      intro y hy _ _
      change decide (y ≤ (low r j).val + r.ε) = true ↔ ¬ a
      rw [decide_eq_true_eq,← not_lt]
      exact not_congr (read_ok r h hj hy)
    · intro y _ t ht
      exact ih _ (by omega) (by omega) t (tracks_step r h (ht true))

theorem strategy_ok (i j k n : Nat) (hi : Clear r i) (hj : Clear r j)
    (l : n ≤ i) (m : i < j) (u : j < n+k) (s : Point) (a b : Prop)
    (ha : Tracks r n (s false) a) (hb : Tracks r n (s true) b) :
    Robust r (strategy r i j k n) s (¬ a ∧ b) := by
  induction k generalizing n s with
  | zero => omega
  | succ k ih =>
    rw [strategy]
    split
    · next e =>
      subst n
      intro y hy t ht
      dsimp only
      have e := read_ok r hb hi hy
      split
      · next v =>
        rw [and_iff_left (e.mp v)]
        exact finish_ok r j k _ hj m (by omega) t a (tracks_step r ha (ht true))
      · next v =>
        change false = true ↔ _
        exact iff_of_false (by decide) (fun h => v (e.mpr h.2))
    · intro y _ t ht
      exact ih (n+1) (by omega) (by omega) t
        (tracks_step r ha (ht false)) (tracks_step r hb (ht true))

theorem initial (s : Point) (h : prior r s) (i : Bool) :
    Tracks r 0 (s i) ((s i).val ≠ 0) := by
  constructor
  · intro e
    exact (not_not.mp e).le
  · exact fun ne _ => (h i).resolve_left ne

theorem exact_budget (k : Nat) : Goal r k ↔ Window r k := by
  constructor
  · rintro ⟨_,h⟩
    exact necessary r h
  · rintro ⟨i,j,m,u,hi,hj⟩
    refine ⟨strategy r i j k 0,?_⟩
    intro s h
    have g := strategy_ok r i j k 0 hi hj (Nat.zero_le _) m (by omega) s _ _
      (initial r s h false) (initial r s h true)
    simp only [ne_eq,not_not] at g
    rw [target_iff]
    exact g

end
end Nullivance.Recognition.Destructive.Plane
