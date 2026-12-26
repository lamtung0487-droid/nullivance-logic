import Std
namespace Nullivance.PaperIII

/-- The search engine uses only two Boolean answers per round. -/
def agree (a : Bool × Bool) : Option Bool :=
  if a.1 = a.2 then some a.1 else none

def scan (read : Nat → Bool × Bool) : Nat → Nat → Option (Nat × Bool)
  | _, 0 => none
  | k, n+1 =>
    match agree (read k) with
    | some b => some (k,b)
    | none => scan read (k+1) n

theorem first_hit (read : Nat → Bool × Bool) (k n j : Nat) (b : Bool) :
    scan read k n = some (j,b) ↔
      k ≤ j ∧ j < k+n ∧ agree (read j) = some b ∧
        ∀ i, k ≤ i → i < j → agree (read i) = none := by
  induction n generalizing k with
  | zero =>
    rw [scan]
    exact ⟨by intro h; contradiction,fun h => by omega⟩
  | succ n ih =>
    rw [scan]
    cases e : agree (read k) with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨l,u,a,p⟩
        refine ⟨by omega,by omega,a,?_⟩
        intro i hi lt
        by_cases he : i = k
        · exact he.symm ▸ e
        · exact p i (by omega) lt
      · rintro ⟨l,u,a,p⟩
        have hn : k ≠ j := by intro eq; subst j; rw [e] at a; contradiction
        exact ⟨by omega,by omega,a,fun i hi => p i (by omega)⟩
    | some c =>
      constructor
      · intro h
        cases h
        exact ⟨(Nat.le_refl _),by omega,e,fun i l u => by omega⟩
      · rintro ⟨l,u,a,p⟩
        have eq : k = j := by
          apply Nat.le_antisymm l
          apply Nat.le_of_not_lt
          intro h
          have t := p k (Nat.le_refl _) (by omega)
          rw [e] at t
          contradiction
        subst j
        rw [e] at a
        cases a
        rfl

theorem scan_until (read : Nat → Bool × Bool) (k n : Nat) :
    scan read k n = none ↔ ∀ i, k ≤ i → i < k+n → agree (read i) = none := by
  induction n generalizing k with
  | zero => exact iff_of_true rfl (fun i l u => by omega)
  | succ n ih =>
    rw [scan]
    cases e : agree (read k) with
    | none =>
      simp only [ih]
      constructor
      · intro h i l u
        by_cases he : i = k
        · subst i; exact e
        · exact h i (by omega) (by omega)
      · exact fun h i l u => h i (by omega) (by omega)
    | some c =>
      constructor
      · intro h; contradiction
      · intro h
        have t := h k (Nat.le_refl _) (by omega)
        rw [e] at t
        contradiction


/-- Charge one unit each time a pair is read, including the terminal hit. -/
def pairsRead (read : Nat → Bool × Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | k, n+1 =>
    match agree (read k) with
    | some _ => 1
    | none => pairsRead read (k+1) n + 1

theorem pairs_exact (read : Nat → Bool × Bool) (k n : Nat) :
    pairsRead read k n = match scan read k n with
      | some (j,_) => j-k+1
      | none => n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [pairsRead,scan]
    cases e : agree (read k) with
    | some b => simp
    | none =>
      simp only [ih]
      cases h : scan read (k+1) n with
      | none => rfl
      | some p =>
        obtain ⟨j,b⟩ := p
        have l := ((first_hit _ _ _ _ _).mp h).1
        simp only
        omega

theorem scan_resume (read : Nat → Bool × Bool) (k n m : Nat) :
    scan read k (n+m) = match scan read k n with
      | some w => some w
      | none => scan read (k+n) m := by
  induction n generalizing k with
  | zero => simp [scan]
  | succ n ih =>
    rw [Nat.succ_add,scan,scan]
    cases e : agree (read k) with
    | some b => rfl
    | none =>
      rw [show k+n.succ = k+1+n by omega]
      exact ih (k+1)

/- Section 9 walkthrough, exact thousandths. h - q ≤ v is tested as h ≤ q + v.
   Pivots 220, 235, 230 then repeat 230. -/
private def sample (u v i : Nat) : Bool × Bool :=
  let q := if i = 0 then 220 else if i = 1 then 235 else 230
  (decide (q ≤ u), decide (500 ≤ q+v))

#guard scan (sample 230 280) 0 0 == none
#guard scan (sample 230 280) 0 3 == some (0,true)
#guard scan (sample 230 270) 0 2 == none
#guard scan (sample 230 270) 2 1 == some (2,true)
#guard scan (sample 230 270) 0 3 == some (2,true)
#guard pairsRead (sample 230 270) 0 3 == 3
#guard scan (sample 230 260) 0 3 == some (1,false)
#guard pairsRead (sample 230 260) 0 3 == 2

#print axioms first_hit
#print axioms scan_until
#print axioms pairs_exact
#print axioms scan_resume
end Nullivance.PaperIII
