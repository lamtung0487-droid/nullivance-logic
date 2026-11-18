import Nullivance.RecognitionBoundedReceive

namespace Nullivance.Recognition.SourceStatus

inductive Event where
  | bit (value : Bool)
  | eof
  | pending
  | failed (code : ℕ)
  deriving DecidableEq, Repr

abbrev Source := ℕ → Event

inductive Stop where
  | pending (index : ℕ)
  | failed (index code : ℕ)
  deriving DecidableEq, Repr

def Stop.index : Stop → ℕ
  | .pending i => i
  | .failed i _ => i

def Stop.event : Stop → Event
  | .pending _ => .pending
  | .failed _ c => .failed c

structure Receipt where
  result : Except Stop BoundedReceive.Outcome
  reads : ℕ
  made : ℕ
  deriving DecidableEq, Repr

/-- Fail fast on pending/error, preserving position and error code.
No retries; only an explicit EOF can complete a snapshot. -/
def receive (source : Source) : ℕ → ℕ → Receipt
  | 0,i => match source i with
    | .eof => ⟨.ok (.complete []),1,0⟩
    | .bit _ => ⟨.ok .limited,1,0⟩
    | .pending => ⟨.error (.pending i),1,0⟩
    | .failed c => ⟨.error (.failed i c),1,0⟩
  | b+1,i => match source i with
    | .eof => ⟨.ok (.complete []),1,0⟩
    | .pending => ⟨.error (.pending i),1,0⟩
    | .failed c => ⟨.error (.failed i c),1,0⟩
    | .bit bit =>
      let r := receive source b (i+1)
      match r.result with
      | .error e => ⟨.error e,1+r.reads,r.made⟩
      | .ok .limited => ⟨.ok .limited,1+r.reads,r.made⟩
      | .ok (.complete xs) => ⟨.ok (.complete (bit::xs)),1+r.reads,1+r.made⟩

def Matches (source : Source) : ℕ → List Bool → Prop
  | i,[] => source i = .eof
  | i,b::bs => source i = .bit b ∧ Matches source (i+1) bs

theorem complete_iff (source : Source) (budget i : ℕ) (xs : List Bool) :
    (receive source budget i).result = .ok (.complete xs) ↔
      xs.length ≤ budget ∧ Matches source i xs := by
  induction budget generalizing i xs with
  | zero => cases h : source i <;> cases xs <;> simp [receive,Matches,h]
  | succ b ih =>
    cases h : source i with
    | eof => cases xs <;> simp [receive,Matches,h]
    | pending => cases xs <;> simp [receive,Matches,h]
    | failed c => cases xs <;> simp [receive,Matches,h]
    | bit bit =>
      cases hr : (receive source b (i+1)).result with
      | error e =>
        have hn (ys : List Bool) : ¬ (ys.length ≤ b ∧ Matches source (i+1) ys) := by
          rw [← ih (i+1) ys,hr]; simp
        cases xs with
        | nil => simp [receive,Matches,h,hr]
        | cons x xs =>
          simp [receive,Matches,h,hr]
          intro hl _ hm
          exact hn xs ⟨hl,hm⟩
      | ok out => cases out with
        | limited =>
          have hn (ys : List Bool) : ¬ (ys.length ≤ b ∧ Matches source (i+1) ys) := by
            rw [← ih (i+1) ys,hr]; simp
          cases xs with
          | nil => simp [receive,Matches,h,hr]
          | cons x xs =>
            simp [receive,Matches,h,hr]
            intro hl _ hm
            exact hn xs ⟨hl,hm⟩
        | complete ys =>
          have he (zs : List Bool) : zs = ys ↔ zs.length ≤ b ∧ Matches source (i+1) zs := by
            rw [← ih (i+1) zs,hr]; simp [eq_comm]
          cases xs with
          | nil => simp [receive,Matches,h,hr]
          | cons x xs => simp [receive,Matches,h,hr,← he xs,and_left_comm,eq_comm]

theorem bounds (source : Source) (budget i : ℕ) :
    (receive source budget i).reads ≤ budget+1 ∧ (receive source budget i).made ≤ budget := by
  induction budget generalizing i with
  | zero => cases h : source i <;> simp [receive,h]
  | succ b ih =>
    have ht := ih (i+1)
    cases h : source i with
    | eof => simp [receive,h]
    | pending => simp [receive,h]
    | failed c => simp [receive,h]
    | bit bit =>
      cases hr : (receive source b (i+1)).result with
      | error e => simp [receive,h,hr]; omega
      | ok out => cases out <;> simp [receive,h,hr] <;> omega

/-- Every propagated stop has a real matching observation in the query window;
no output bit-list cons cells have been constructed. -/
theorem stop_origin (source : Source) (budget i : ℕ) (e : Stop)
    (h : (receive source budget i).result = .error e) :
    source e.index = e.event ∧ i ≤ e.index ∧ e.index ≤ i+budget ∧
      (receive source budget i).made = 0 := by
  induction budget generalizing i e with
  | zero =>
    cases hs : source i with
    | eof => simp [receive,hs] at h
    | bit bit => simp [receive,hs] at h
    | pending =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,Stop.index,Stop.event]
    | failed c =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,Stop.index,Stop.event]
  | succ b ih =>
    cases hs : source i with
    | eof => simp [receive,hs] at h
    | pending =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,Stop.index,Stop.event]
    | failed c =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,Stop.index,Stop.event]
    | bit bit =>
      cases hr : (receive source b (i+1)).result with
      | error err =>
        simp only [receive,hs,hr,Except.error.injEq] at h
        subst e
        obtain ⟨ho,hl,hu,hm⟩ := ih (i+1) err hr
        simp only [receive,hs,hr]
        exact ⟨ho,by omega,by omega,hm⟩
      | ok out => cases out <;> simp [receive,hs,hr] at h

/-- Old sources embed without introducing pending/error or changing counters. -/
def liftSource (source : BoundedReceive.Source) : Source := fun i =>
  match source i with
  | none => .eof
  | some b => .bit b

theorem lift_exact (source : BoundedReceive.Source) (budget i : ℕ) :
    receive (liftSource source) budget i =
      ⟨.ok (BoundedReceive.receive source budget i).result,
        (BoundedReceive.receive source budget i).reads,
        (BoundedReceive.receive source budget i).made⟩ := by
  induction budget generalizing i with
  | zero => cases h : source i <;> simp [receive,liftSource,BoundedReceive.receive,h]
  | succ b ih =>
    cases h : source i with
    | none => simp [receive,liftSource,BoundedReceive.receive,h]
    | some bit =>
      cases hr : (BoundedReceive.receive source b (i+1)).result <;>
        simp [receive,liftSource,BoundedReceive.receive,h,ih,hr]

/-- Error/pending is an outer error, distinct from both limited and checked none. -/
def restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) : Except Stop InputLimits.Outcome × ℕ :=
  let r := receive source b 0
  match r.result with
  | .error e => (.error e,r.reads+r.made+1)
  | .ok .limited => (.ok .limited,r.reads+r.made+1)
  | .ok (.complete wire) =>
    let t := InputLimits.restore b n d ref xs wire
    (.ok t.1,r.reads+r.made+1+t.2)

theorem restore_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) :
    (restore b n d ref xs source).2 ≤ 5*b+n*(6*d+14)+13 := by
  obtain ⟨hr,hm⟩ := bounds source b 0
  cases h : (receive source b 0).result with
  | error e => simp only [restore,h]; nlinarith
  | ok out => cases out with
    | limited => simp only [restore,h]; nlinarith
    | complete wire =>
      have ht := InputLimits.restore_bound b n d ref xs wire
      simp only [restore,h]; nlinarith

theorem stop_bypasses (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) (e : Stop) (h : (receive source b 0).result = .error e) :
    restore b n d ref xs source = (.error e,(receive source b 0).reads+1) := by
  have hm := (stop_origin source b 0 e h).2.2.2
  simp [restore,h,hm]

theorem stop_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) (e : Stop) (h : (receive source b 0).result = .error e) :
    (restore b n d ref xs source).2 ≤ b+2 := by
  rw [stop_bypasses b n d ref xs source e h]
  have hr := (bounds source b 0).1
  simp only
  omega

theorem lift_restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : BoundedReceive.Source) :
    restore b n d ref xs (liftSource source) =
      (.ok (BoundedReceive.restore b n d ref xs source).1,
        (BoundedReceive.restore b n d ref xs source).2) := by
  simp only [restore,lift_exact,BoundedReceive.restore]
  cases (BoundedReceive.receive source b 0).result <;> rfl

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (source : Source) (s : ChunkedReference.State)
    (h : (restore b n d ref xs source).1 = .ok (.checked (some s))) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  cases hr : (receive source b 0).result with
  | error e => simp [restore,hr] at h
  | ok out => cases out with
    | limited => simp [restore,hr] at h
    | complete wire =>
      simp only [restore,hr,Except.ok.injEq] at h
      exact InputLimits.resume b n d ref xs suffix wire s h

end Nullivance.Recognition.SourceStatus
