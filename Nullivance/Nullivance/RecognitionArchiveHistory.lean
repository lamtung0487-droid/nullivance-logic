import Nullivance.RecognitionJointRestore
import Nullivance.Recognition

namespace Nullivance.Recognition.ArchiveHistory
open ByteTable JointAppend JointSnapshot

-- Even restricting the decoder to accepted histories of known width is not enough.
private def p : Bytes := #[20,0,40,100]
private def q : Bytes := #[60,0,80,100]
private def u : Bytes := #[50,0,70,100]
def leftHistory : History := [p,q,q]
def rightHistory : History := [p,q,u]
abbrev Archive := {h : History // Good 1 h}

private theorem goodHistory (h : History) (ok : h.all (accepts 1) = true) : Good 1 h :=
  fun b hb => (accepts_iff ..).mp (List.all_eq_true.mp ok b hb)
def left : Archive := ⟨leftHistory, goodHistory _ (by decide)⟩
def right : Archive := ⟨rightHistory, goodHistory _ (by decide)⟩
def summary (h : Archive) := save (Current 1 h.val)

theorem collision : summary left = summary right ∧ left.val ≠ right.val := by
  constructor
  · apply congrArg save
    rw [current_eq,current_eq]
    decide
  · decide

theorem history_identity_not_recognizable :
    ¬ Recognizable summary (fun h => h.val = left.val) :=
  not_recognizable_of_indistinguishable _ _ left right collision.1 rfl (Ne.symm collision.2)

theorem no_decoder : ¬ ∃ decode : List UInt8 → History,
    ∀ h : Archive, decode (summary h) = h.val := by
  rintro ⟨decode, hd⟩
  exact collision.2 ((hd left).symm.trans ((congrArg decode collision.1).trans (hd right)))

-- The information loss also occurs with a nonempty joint feasible domain.
private def feasibleA : History := [#[40,0,60,100], #[30,0,80,100]]
private def feasibleB : History := [#[40,0,60,100], #[35,0,80,100]]
theorem feasible_collision : ∃ l r : Archive, summary l = summary r ∧ l.val ≠ r.val ∧
    ∃ x, CommonFrames 1 l.val x ∧ CommonFrames 1 r.val x := by
  let l : Archive := ⟨feasibleA, goodHistory _ (by decide)⟩
  let r : Archive := ⟨feasibleB, goodHistory _ (by decide)⟩
  let box := [(40,60),(0,100)]
  have hl := feasible_source (n := 1) (h := l.val) (b := box) l.property (by dsimp only [l,box]; decide)
  have hr := feasible_source (n := 1) (h := r.val) (b := box) r.property (by dsimp only [r,box]; decide)
  obtain ⟨x,hx⟩ := hl.2.1
  refine ⟨l,r,?_,by dsimp only [l,r]; decide,x,(hl.2.2 x).mp hx,(hr.2.2 x).mp hx⟩
  apply congrArg save
  rw [current_eq,current_eq]
  dsimp only [l,r]
  decide

structure ByteGap where
  offset : Nat
  expected : Option UInt8
  actual : Option UInt8
  deriving Repr, DecidableEq

def ByteAt (a b : Bytes) (k : Nat) (d : ByteGap) : Prop :=
  k ≤ d.offset ∧ (∀ i, k ≤ i → i < d.offset → a[i]? = b[i]?) ∧
  a[d.offset]? = d.expected ∧ b[d.offset]? = d.actual ∧ d.expected ≠ d.actual

-- One paired cell probe per index, including the end sentinel. No array-to-list copy.
def probe (a b : Bytes) (k : Nat) : Nat → Option ByteGap × Nat
  | 0 => (none, 1)
  | fuel+1 =>
    let x := a[k]?
    let y := b[k]?
    if x = y then
      let t := probe a b (k+1) fuel
      (t.1, 1+t.2)
    else (some ⟨k,x,y⟩, 1)

def ProbeSpec (a b : Bytes) (k fuel : Nat) : Option ByteGap × Nat → Prop
  | (none,w) => (∀ i, k ≤ i → a[i]? = b[i]?) ∧ w = fuel+1
  | (some d,w) => ByteAt a b k d ∧ w = d.offset-k+1

theorem probe_spec (a b : Bytes) (k fuel : Nat) (bound : k+fuel = max a.size b.size) :
    ProbeSpec a b k fuel (probe a b k fuel) := by
  induction fuel generalizing k with
  | zero =>
    refine ⟨fun i hi => ?_, rfl⟩
    rw [Array.getElem?_eq_none (by omega : a.size ≤ i),
      Array.getElem?_eq_none (by omega : b.size ≤ i)]
  | succ f ih =>
    by_cases eq : a[k]? = b[k]?
    · have h := ih (k+1) (by omega)
      cases e : probe a b (k+1) f with
      | mk d w =>
        rw [e] at h
        cases d with
        | none =>
          obtain ⟨rest,cost⟩ := h
          simp only [probe,eq,if_true,e,ProbeSpec]
          refine ⟨?_,by omega⟩
          intro i hi
          by_cases z : i = k
          · simpa [z] using eq
          · exact rest i (by omega)
        | some d =>
          obtain ⟨⟨lower,rest,x,y,ne⟩,cost⟩ := h
          simp only [probe,eq,if_true,e,ProbeSpec]
          refine ⟨⟨by omega, ?_,x,y,ne⟩,by omega⟩
          intro i hi lt
          by_cases z : i = k
          · simpa [z] using eq
          · exact rest i (by omega) lt
    · simp only [probe,eq,if_false,ProbeSpec]
      exact ⟨⟨le_rfl,fun i hi lt => False.elim ((Nat.not_lt_of_ge hi) lt),rfl,rfl,eq⟩, by simp⟩

def compareBytes (a b : Bytes) := probe a b 0 (max a.size b.size)

theorem byte_spec (a b : Bytes) :
    match compareBytes a b with
    | (none,w) => a = b ∧ w = a.size+1
    | (some d,w) => ByteAt a b 0 d ∧ w = d.offset+1 := by
  have h := probe_spec a b 0 (max a.size b.size) (by simp)
  change ProbeSpec a b 0 _ (compareBytes a b) at h
  cases e : compareBytes a b with
  | mk d w =>
    rw [e] at h
    cases d with
    | none =>
      obtain ⟨eq,cost⟩ := h
      have same : a = b := by
        apply Array.ext_getElem?
        exact fun i => eq i (by omega)
      exact ⟨same, by simpa [same] using cost⟩
    | some d => simpa [ProbeSpec] using h

inductive Kind where
  | missingRow | extraRow | byte (d : ByteGap)
  deriving Repr, DecidableEq

abbrev Result := Option (Nat × Kind) × Nat

-- One row/end probe, plus the byte probe tariff for each paired row visited.
def compareRows : History → History → Result
  | [], [] => (none,1)
  | _::_, [] => (some (0,.missingRow),1)
  | [], _::_ => (some (0,.extraRow),1)
  | a::as, b::bs =>
    let (d,w) := compareBytes a b
    match d with
    | some gap => (some (0,.byte gap),1+w)
    | none =>
      let t := compareRows as bs
      (t.1.map (fun (i,g) => (i+1,g)),1+w+t.2)

def full : History → Nat
  | [] => 0
  | p::ps => (p.size+2) + full ps

-- Independent source-level specification at the first row after a common prefix.
inductive FirstRow : History → History → Kind → Nat → Prop where
  | missing (a as) : FirstRow (a::as) [] .missingRow 1
  | extra (b bs) : FirstRow [] (b::bs) .extraRow 1
  | byte (a as b bs d) (h : ByteAt a b 0 d) :
      FirstRow (a::as) (b::bs) (.byte d) (d.offset+2)

def Spec (a b : History) : Result → Prop
  | (none,w) => a = b ∧ w = full a + 1
  | (some (i,g),w) => ∃ pre as bs tailCost,
      a = pre ++ as ∧ b = pre ++ bs ∧ pre.length = i ∧
      FirstRow as bs g tailCost ∧ w = full pre + tailCost

theorem history_spec (a b) : Spec a b (compareRows a b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs => exact ⟨[],[],b::bs,1,rfl,rfl,rfl,.extra ..,rfl⟩
  | cons a as ih =>
    cases b with
    | nil => exact ⟨[],a::as,[],1,rfl,rfl,rfl,.missing ..,rfl⟩
    | cons b bs =>
      have hp := byte_spec a b
      cases ep : compareBytes a b with
      | mk d w =>
        rw [ep] at hp
        cases d with
        | some d =>
          obtain ⟨atGap,cost⟩ := hp
          simp only [compareRows,ep,Spec]
          exact ⟨[],a::as,b::bs,_,rfl,rfl,rfl,.byte _ _ _ _ _ atGap,by simp [full,cost]; omega⟩
        | none =>
          obtain ⟨rfl,cost⟩ := hp
          have hs := ih bs
          cases es : compareRows as bs with
          | mk answer u =>
            rw [es] at hs
            cases answer with
            | none =>
              obtain ⟨rfl,work⟩ := hs
              simp [compareRows,ep,es,Spec,full,cost,work]; omega
            | some z =>
              obtain ⟨i,g⟩ := z
              obtain ⟨pre,us,vs,t,rfl,rfl,rfl,head,work⟩ := hs
              simp only [compareRows,ep,es,Option.map_some,Spec]
              exact ⟨a::pre,us,vs,t,rfl,rfl,rfl,head,by simp [full,cost,work]; omega⟩

theorem accepted_iff (a b) : (compareRows a b).1 = none ↔ a = b := by
  have h := history_spec a b
  cases e : compareRows a b with
  | mk d w =>
    rw [e] at h
    cases d with
    | none => exact ⟨fun _ => h.1,fun _ => rfl⟩
    | some z =>
      obtain ⟨i,g⟩ := z
      obtain ⟨pre,as,bs,t,rfl,rfl,_,head,_⟩ := h
      simp only [Option.some_ne_none, false_iff, List.append_cancel_left_eq]
      intro eq
      cases head with
      | missing | extra => contradiction
      | byte a as b bs d h =>
        have same : a = b := (List.cons.inj eq).1
        obtain ⟨_,_,x,y,ne⟩ := h
        cases same
        exact ne (x.symm.trans y)

end Nullivance.Recognition.ArchiveHistory
