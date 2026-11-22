import Nullivance.RecognitionJointAppendHistory
import Nullivance.RecognitionCheckpointBytes

namespace Nullivance.Recognition.JointSnapshot
open JointAppend JointMeasurements ByteTable

/-- A digit is escaped by a 1, a field ends in 0. Little-endian digits of zero are empty. -/
def frame : List CheckpointByte → List UInt8
  | [] => [0]
  | b::bs => 1 :: UInt8.ofFin b :: frame bs

def unframe : List UInt8 → Option (List CheckpointByte × List UInt8)
  | [] => none
  | b::bs => if b = 0 then some ([],bs) else
      match bs with
      | [] => none
      | a::rest => if b = 1 then (unframe rest).map (fun (ds,t) => (a.toFin::ds,t)) else none

theorem unframe_frame (ds tail) : unframe (frame ds ++ tail) = some (ds,tail) := by
  induction ds with
  | nil => cases tail <;> simp [frame,unframe]
  | cons d ds ih => simp [frame,unframe,ih]

def fields : List Ext → List Nat
  | [] => []
  | e::es => e.lo :: e.hi :: e.loRow :: e.hiRow :: fields es

theorem fields_inj : Function.Injective fields := by
  intro a
  induction a with
  | nil => intro b eq; cases b <;> simp_all [fields]
  | cons a as ih =>
    intro b eq
    cases b with
    | nil => simp [fields] at eq
    | cons b bs =>
      cases a; cases b
      simp only [fields,List.cons.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl,t⟩ := eq
      rw [ih t]

def body (ws : List Nat) := ws.flatMap fun w => frame (encodeNatBytes w)

theorem body_inj : Function.Injective body := by
  intro ws
  induction ws with
  | nil =>
    intro vs e
    cases vs with
    | nil => rfl
    | cons v vs =>
      have rev := e.symm
      simp only [body,List.flatMap_nil,List.flatMap_cons,List.append_eq_nil_iff] at rev
      have he := rev.1
      cases h : encodeNatBytes v <;> simp [h,frame] at he
  | cons w ws ih =>
    intro vs e
    cases vs with
    | nil =>
      simp only [body,List.flatMap_nil,List.flatMap_cons,List.append_eq_nil_iff] at e
      have he := e.1
      cases h : encodeNatBytes w <;> simp [h,frame] at he
    | cons v vs =>
      change frame (encodeNatBytes w) ++ body ws = frame (encodeNatBytes v) ++ body vs at e
      have eq := congrArg unframe e
      simp only [unframe_frame,Option.some.injEq,Prod.mk.injEq] at eq
      have num := congrArg decodeNatBytes eq.1
      simp only [decodeNatBytes_encode] at num
      rw [num,ih eq.2]

def save {n} (s : State n) : List UInt8 :=
  78 :: 74 :: 1 :: body (n :: s.count :: fields s.data.toList)

theorem save_inj {n} : Function.Injective (@save n) := by
  rintro ⟨k,a⟩ ⟨j,b⟩ e
  simp only [save,List.cons.injEq,true_and] at e
  have eq := body_inj e
  simp only [List.cons.injEq,true_and] at eq
  obtain ⟨rfl,h⟩ := eq
  have t := fields_inj h
  cases a; cases b
  simp_all

end Nullivance.Recognition.JointSnapshot
