import Nullivance.RecognitionJointAppend

namespace Nullivance.Recognition.JointAppend
open ByteTable JointMeasurements

/-- Test/reference encoder only. update never calls it. The physical batch
header represents n,R only through 255; the payload lemma needs no such cap. -/
def pack (n : Nat) (h : History) : Bytes := Array.ofFn fun j : Fin (3+4*h.length*n) =>
  if j.val < 3 then
    if j.val = 0 then h.length.toUInt8 else if j.val = 1 then n.toUInt8 else 0
  else
    let k := (j.val-3)/(2*n)
    let c := (j.val-3)%(2*n)
    if k < h.length then ((frameAt h k)[c]?).getD 0
    else ((frameAt h (k-h.length))[2*n+c]?).getD 0

theorem pack_size (n h) : (pack n h).size = 3+4*h.length*n := by simp [pack]

private theorem payload (n h k c) (hk : k < 2*h.length) (hc : c < 2*n) :
    octet (pack n h) (pos n k c) =
      if k < h.length then L h c k else U h n c (k-h.length) := by
  have lim := Nat.mul_le_mul_right n hk
  rw [Nat.succ_mul] at lim
  have idx : pos n k c < 3+4*h.length*n := by unfold pos; nlinarith
  have off : pos n k c - 3 = (2*n)*k+c := by unfold pos; rw [show 2*(k*n) = (2*n)*k by ring]; omega
  have header : ¬ pos n k c < 3 := by unfold pos; omega
  by_cases p : k < h.length <;>
    simp [octet,pack,idx,header,off,Nat.mul_add_div (by omega : 0 < 2*n),
      Nat.div_eq_of_lt hc,Nat.mod_eq_of_lt hc,p,L,U]

theorem pack_cells {n h c i} (hc : c < 2*n) (hi : i < h.length) :
    low (pack n h) n c i = L h c i ∧ high (pack n h) h.length n c i = U h n c i := by
  simp [low,high,payload n h i c (by omega) hc,hi,payload n h (h.length+i) c (by omega) hc]

theorem pack_normal {n h} (hg : Good n h) : Normal (pack n h) h.length n := by
  intro i hi c hc
  rw [(pack_cells hc hi).1,(pack_cells hc hi).2]
  have g := hg h[i] (List.getElem_mem hi)
  simpa [L,U,frameAt,hi] using g.2 c hc

theorem listing_batch (n h) : listing (rebuild n h) = entries (pack n h) h.length n := by
  unfold listing rebuild entries
  congr 1
  funext c
  simp only [Vector.getElem_ofFn,Prod.mk.injEq,true_and]
  unfold summary
  cases hk : h.length with
  | zero => rfl
  | succ k =>
    apply ext_agrees
    · intro i hi
      exact (pack_cells c.isLt (by omega : i < h.length)).1.symm
    · intro i hi
      simpa [hk] using (pack_cells c.isLt (by omega : i < h.length)).2.symm

/-- Translate an immutable (row, packet offset) witness to DR-0194 addresses
for this prefix. Feasible results and source occurrence identities are unchanged. -/
def toBatch (n r : Nat) : Answer → Answer
  | .conflict z => .conflict {z with
      loByte := 3+2*(z.loRow*n)+z.loByte,
      hiByte := 3+2*((r+z.hiRow)*n)+(z.hiByte-2*n)}
  | a => a

theorem diagnose_eq (n h) :
    toBatch n h.length (report (rebuild n h)).1 = (diagnose (pack n h) h.length n).1 := by
  simp only [report,diagnose,(cache_spec ..).1,listing_batch]
  cases he : (pick (entries (pack n h) h.length n)).1 <;> simp [toBatch,localCite,cite,pos]

theorem header_eq {n h} (hn : n < 256) (hr : h.length < 256) :
    octet (pack n h) 0 = h.length ∧ octet (pack n h) 1 = n ∧ octet (pack n h) 2 = 0 := by
  have h1 : 1 < 3+4*h.length*n := by omega
  have h2 : 2 < 3+4*h.length*n := by omega
  simp [octet,pack,h1,h2,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hn]

theorem run_eq {n h} (hg : Good n h) (hn : n < 256) (hr : h.length < 256) :
    toBatch n h.length (report (rebuild n h)).1 = (JointMeasurements.run (pack n h)).1 := by
  obtain ⟨a,b,c⟩ := header_eq hn hr
  have f : JointMeasurements.Framed (pack n h) := by simp [JointMeasurements.Framed,a,b,c,pack_size]
  have v := (validate_spec ..).1.mpr (pack_normal hg)
  simpa only [JointMeasurements.framed_run f,a,b,v,if_true] using diagnose_eq n h

theorem updated_eq_batch {n h p} (hg : Good n h) (hp : GoodFrame n p)
    (hn : n < 256) (hr : h.length+1 < 256) :
    toBatch n (h.length+1) (update (rebuild n h) p).2.1 =
      (JointMeasurements.run (pack n (h++[p]))).1 := by
  rw [(update_rebuild h hp).2]
  have g : Good n (h++[p]) := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hg b hb
    · simpa [List.mem_singleton.mp hb] using hp
  simpa using run_eq g hn (by simpa using hr)

end Nullivance.Recognition.JointAppend
