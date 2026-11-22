import Nullivance.RecognitionJointAppendBatch

namespace Nullivance.Recognition.JointAppend
open ByteTable JointMeasurements

def Evidence (n : Nat) (h : History) (z : Clash) : Prop :=
  let c := 2*z.atom+z.channel
  z.atom < n ∧ z.channel < 2 ∧ z.loByte = c ∧ z.hiByte = 2*n+c ∧
  ∃ (li : z.loRow < h.length) (ui : z.hiRow < h.length),
    z.loRow ≠ z.hiRow ∧
    ∃ (lb : z.loByte < h[z.loRow].size) (ub : z.hiByte < h[z.hiRow].size),
      z.loValue = (h[z.loRow][z.loByte]).toNat ∧
      z.hiValue = (h[z.hiRow][z.hiByte]).toNat ∧ z.hiValue < z.loValue

/-- Literal old source bytes survive extension, even if the next deterministic
batch verdict chooses a different (tighter) contradiction. -/
theorem evidence_persists {n h z} (e : Evidence n h z) (suffix : History) :
    Evidence n (h++suffix) z := by
  obtain ⟨atn,ch,lo,hi,li,ui,ne,lb,ub,vl,vu,lt⟩ := e
  refine ⟨atn,ch,lo,hi,by simp; omega,by simp; omega,ne,?_,?_,?_,?_,lt⟩
  · simpa [List.getElem_append,li] using lb
  · simpa [List.getElem_append,ui] using ub
  · simpa [List.getElem_append,li] using vl
  · simpa [List.getElem_append,ui] using vu

theorem conflict_source {n h z} (hg : Good n h) (out : (report (rebuild n h)).1 = .conflict z) :
    Evidence n h z := by
  have orig := out
  simp only [report] at orig
  split at orig
  · contradiction
  · rename_i e found
    injection orig with ze
    subst z
    have hm := List.mem_of_find?_eq_some (show (listing (rebuild n h)).find? _ = some e by
      rw [← (pick_spec ..).1]; exact found)
    obtain ⟨c,he⟩ := List.mem_ofFn.mp hm
    have ec : e.1 = c.val := (congrArg Prod.fst he).symm
    have diag := diagnose_eq n h
    rw [out] at diag
    have sp := diagnose_spec (pack_size n h) (pack_normal hg)
    rw [← diag] at sp
    obtain ⟨atn,ch,li,ui,ne,elb,eub,lb,ub,vl,vu,lt⟩ := sp.1
    change e.2.loRow < h.length at li
    change e.2.hiRow < h.length at ui
    have gl := hg _ (List.getElem_mem li)
    have gu := hg _ (List.getElem_mem ui)
    simp only [localCite,cite,Nat.add_sub_cancel_left] at lb ub vl vu
    have v₁ : e.2.lo = low (pack n h) n e.1 e.2.loRow := by
      simpa [low,pos,octet,lb] using vl
    have v₂ : e.2.hi = high (pack n h) h.length n e.1 e.2.hiRow := by
      simpa [high,pos,octet,ub] using vu
    have hc : e.1 < 2*n := ec ▸ c.isLt
    rw [(pack_cells hc li).1] at v₁
    rw [(pack_cells hc ui).2] at v₂
    have lb' : e.1 < h[e.2.loRow].size := by rw [gl.1]; omega
    have ub' : 2*n+e.1 < h[e.2.hiRow].size := by rw [gu.1]; omega
    refine ⟨atn,ch,?_,?_,li,ui,ne,lb',ub',?_,?_,lt⟩
    · simp [localCite,cite,Nat.div_add_mod]
    · simp [localCite,cite,Nat.div_add_mod]
    · simpa [localCite,cite,L,frameAt,octet,li,lb'] using v₁
    · simpa [localCite,cite,U,frameAt,octet,ui,ub'] using v₂

end Nullivance.Recognition.JointAppend
