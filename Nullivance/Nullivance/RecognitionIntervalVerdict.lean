import Nullivance.RecognitionIntervalWire

namespace Nullivance.Recognition.IntervalWire
open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous
open TableHull TableImport FormulaBox PatternChecker ThresholdPatterns AlternativeBoxes CompatibleSet

private theorem flat_mem (bs r n v) : v ∈ states (rows n (raw bs r n)) ↔
    ∃ k < 2*r, point bs n k = v := by
  simp [states,rows,raw,ByteTable.table,point,Fin.exists_iff]

def Describes {r} (bs : ByteTable.Bytes) (n : Nat) (boxes : Fin r → Box) :=
  ∀ i, (boxes i).lower = point bs n i ∧ (boxes i).upper = point bs n (r+i)

private theorem flat_ends {bs r n} {boxes : Fin r → Box} (h : Describes bs n boxes) :
    states (rows n (raw bs r n)) = ends boxes := by
  ext v
  rw [flat_mem]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hi,e⟩ := owner_spec hk
    let i : Fin r := ⟨owner r k,hi⟩
    refine ⟨i,?_⟩
    rcases e with e | e
    · exact Or.inl ((congrArg (point bs n) e).trans (h i).1.symm)
    · exact Or.inr ((congrArg (point bs n) e).trans (h i).2.symm)
  · rintro ⟨i,hv | hv⟩
    · exact ⟨i,by omega,((h i).1.symm.trans hv.symm)⟩
    · exact ⟨r+i,by omega,((h i).2.symm.trans hv.symm)⟩

private theorem extend_fit {ι} {boxes : ι → Box} {outer : Box}
    (he : ∀ v ∈ ends boxes, Fits outer v) : ∀ v ∈ worlds boxes, Fits outer v := by
  rintro v ⟨i,hl,hu⟩
  have l := (he _ ⟨i,Or.inl rfl⟩).1
  have u := (he _ ⟨i,Or.inr rfl⟩).2
  exact ⟨fun a => ⟨(l a).1.trans (hl a).1,(l a).2.trans (hl a).2⟩,
    fun a => ⟨(hu a).1.trans (u a).1,(hu a).2.trans (u a).2⟩⟩

def Witness {r} (τ : ℝ) (A : List Nat) (boxes : Fin r → Box) (outer : Box) : Verdict → Prop
  | .infeasible => False
  | .exactRows i j => ∃ (hi : i < r) (hj : j < r),
      Match τ A (boxes ⟨i,hi⟩).lower outer.lower ∧ Match τ A (boxes ⟨j,hj⟩).upper outer.upper
  | .separator s p => Uses A p ∧ Forces (worlds boxes) (fun v => Holds τ s (evalC v p)) ∧
      ¬ Certifies outer τ s p

private theorem adjust {τ A x} {outer : Box} (b : Box) (h : Fits b x)
    (lo : Below outer.lower b.lower) (up : Below b.upper outer.upper) :
    (Match τ A x outer.lower → Match τ A b.lower outer.lower) ∧
    (Match τ A x outer.upper → Match τ A b.upper outer.upper) := by
  have mono {v w} (hh : Below v w) (l : Lit) : val v l ≤ val w l :=
    (eval_mono _ _ hh (literal l)).1
  exact ⟨fun m l hl => ⟨fun t => (m l hl).1 (t.trans (mono h.1 l)),fun t => t.trans (mono lo l)⟩,
    fun m l hl => ⟨fun t => t.trans (mono up l),fun t => ((m l hl).2 t).trans (mono h.2 l)⟩⟩

/-- The public indices refer to original interval occurrences, not indices in
the doubled endpoint table. Prove validity on the whole union, not just samples. -/
theorem checked_spec {bs v} (out : (run bs).1 = .decoded (.checked v)) :
    let r := ByteTable.octet bs 0; let n := ByteTable.octet bs 1
    let τ : ℝ := ByteTable.scalar bs 2
    ∃ (boxes : Fin r → Box) (outer : Box), 0 < r ∧ Describes bs n boxes ∧
      (∀ x ∈ worlds boxes, Fits outer x) ∧
      (∀ c : Box, (∀ x ∈ worlds boxes, Fits c x) → Below c.lower outer.lower ∧ Below outer.upper c.upper) ∧
      Witness τ (List.range n) boxes outer v := by
  let r := ByteTable.octet bs 0
  let n := ByteTable.octet bs 1
  let q := ByteTable.scalar bs 2
  let rs := raw bs r n
  obtain ⟨_,scan,h⟩ := decoded_origin out
  change project r (execute q n rs).1 = .checked v at h
  have spec := execute_spec q n rs
  generalize he : (execute q n rs).1 = ans at h spec
  cases ans with
  | empty | badWidth | badValue => simp [project] at h
  | checked z =>
    obtain ⟨_,hne,outer,fit,least,hz⟩ := spec
    have hr : 0 < r := by
      by_contra! hn
      have : r = 0 := by omega
      simp [rs,ByteTable.table,this] at hne
    have atFit (k) (hk : k < 2*r) := fit _ ((flat_mem ..).2 ⟨k,hk,rfl⟩)
    let boxes (i : Fin r) : Box :=
      ⟨point bs n i,point bs n (r+i),fits_square _ _ (atFit i (by omega)),
        fits_square _ _ (atFit (r+i) (by omega)),(order_iff ..).1 scan i i.isLt⟩
    have dh : Describes bs n boxes := fun _ => ⟨rfl,rfl⟩
    have ee := flat_ends dh
    have ef : ∀ x ∈ ends boxes, Fits outer x := fun x hx => fit x (ee.symm ▸ hx)
    have wf := extend_fit ef
    refine ⟨boxes,outer,hr,dh,wf,fun c hc => least c (fun x hx => hc x (ends_mem _ (ee ▸ hx))),?_⟩
    cases z with
    | infeasible =>
      change rows n rs = [] at hz
      simp [rows] at hz
      contradiction
    | separator s p =>
      simp [project] at h
      subst v
      obtain ⟨uses,all,miss⟩ := hz
      exact ⟨uses,⟨⟨_,⟨0,hr⟩,lower_fits _⟩,(all_iff_ends ..).2
        (fun x hx => all x (ee.symm ▸ hx))⟩,miss⟩
    | exactRows a b =>
      simp [project] at h
      subst v
      obtain ⟨ha,hb,low,high⟩ := hz
      have len : (rows n rs).length = 2*r := by simp [rs,rows,ByteTable.table]
      have adj (k) (hk : k < (rows n rs).length) :
          let i : Fin r := ⟨owner r k,(owner_spec (len ▸ hk)).1⟩
          (Match (q:ℝ) (List.range n) (liftRow (rows n rs)[k]) outer.lower →
            Match (q:ℝ) (List.range n) (boxes i).lower outer.lower) ∧
          (Match (q:ℝ) (List.range n) (liftRow (rows n rs)[k]) outer.upper →
            Match (q:ℝ) (List.range n) (boxes i).upper outer.upper) := by
        dsimp only
        let i : Fin r := ⟨owner r k,(owner_spec (len ▸ hk)).1⟩
        have eqp : liftRow (rows n rs)[k] = point bs n k := by simp [rs,rows,ByteTable.table,point]
        have member : Fits (boxes i) (point bs n k) := by
          rcases (owner_spec (len ▸ hk)).2 with eq | eq
          · exact (congrArg (Fits (boxes i)) (congrArg (point bs n) eq)).mpr (lower_fits _)
          · exact (congrArg (Fits (boxes i)) (congrArg (point bs n) eq)).mpr (upper_fits _)
        exact adjust (boxes i) (eqp ▸ member)
          (ef _ ⟨i,Or.inl rfl⟩).1 (ef _ ⟨i,Or.inr rfl⟩).2
      exact ⟨(owner_spec (len ▸ ha)).1,(owner_spec (len ▸ hb)).1,
        (adj a ha).1 low,(adj b hb).2 high⟩

end Nullivance.Recognition.IntervalWire
