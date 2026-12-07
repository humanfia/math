import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.LeeExtremal
import Submission.Lib.SparseLeePairing
import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Pairing

namespace Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing LeeExtremal
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

variable {b : KnotBraid}

private theorem four_chains (low : Bool) (z w f g : Entries b)
    (hd : detTest ⟨low, encode z, encode w, encode f, encode g⟩)
    (hz : Supported z low false ∧ Closed z false) (hw : Supported w low false ∧ Closed w false)
    (hf : Supported f low true ∧ Closed f true) (hg : Supported g low true ∧ Closed g true) :
    SparseLeePairing.check b ⟨low, encode z, encode w, encode f, encode g⟩ = true := by
  apply check_of_chains hd
  intro t ht
  refine ⟨(checkChain_encode (ht.mono ?_) low false).mpr hz,
    (checkChain_encode (ht.mono ?_) low false).mpr hw,
    (checkChain_encode (ht.mono ?_) low true).mpr hf,
    (checkChain_encode (ht.mono ?_) low true).mpr hg⟩
  all_goals intro x hx; simp only [List.mem_append]; tauto

private theorem input_spec {v : Chain} {d : Bool} (h : LeeExtremal.check b d v = true) :
    ∃ r : ℤ, (∀ x ∈ v, degree b x.1 % 4 = r ∧ 3 ≤ if d then -degree b x.1 else degree b x.1) ∧
      evaluation b v ≠ 0 ∧ checkChain b (layouts b v) d d v = true := by
  cases v with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨k,n⟩ := x
    simp only [LeeExtremal.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at h
    exact ⟨degree b k % 4, h.1.1, h.1.2, h.2⟩

end Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing LeeExtremal
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

theorem Submission.Piccirillo.sparsePairingOfExtremalChain :
    ∀ (b : Submission.Lib.BraidLee.KnotBraid) (dual : Bool) (v : Submission.Lib.SparseLeePairing.Chain),
      Submission.Lib.LeeExtremal.check b dual v = true →
      Submission.Lib.SparseLeePairing.check b (Submission.Lib.LeeExtremal.complete b dual v) = true := by
  intro b d v h
  obtain ⟨r,hr,he,hcheck⟩ := input_spec h
  obtain ⟨w,rfl⟩ := exists_encode (layouts_covers b v) hcheck
  obtain ⟨hs,hc⟩ := (checkChain_encode (layouts_covers b (encode w)) d d).mp hcheck
  have degrees (x : Enhancement b × ℤ) (hx : x ∈ w) :=
    hr (key x.1,x.2) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have bound (x : Enhancement b × ℤ) (hx : x ∈ w) :
      3 ≤ if d then -quantumDegree x.1 else quantumDegree x.1 := by
    simpa only [degree_key (hs x hx).1] using (degrees x hx).2
  have hp : evaluate w (orientationRow b false) ≠ 0 := by
    rw [← evaluation_encode]
    exact_mod_cast he
  have hn := opposite_nonzero (fun x hx => (degrees x hx).1) hp
  have hd := completion_det w d hp hn
  have hw := supported_toggle hs bound
  have cw := closed_toggle hc
  cases d <;> simp only [complete, Bool.false_eq_true, ite_false, ite_true, markedX_encode,
    ← encode_vertical] at hd ⊢
  · exact four_chains _ _ _ _ _ hd ⟨hs,hc⟩ ⟨hw,cw⟩
      ⟨supported_vertical _ _ _ (by decide), closed_vertical _ _⟩
      ⟨supported_vertical _ _ _ (by decide), closed_vertical _ _⟩
  · exact four_chains _ _ _ _ _ hd
      ⟨supported_vertical _ _ _ (by decide), closed_vertical _ _⟩
      ⟨supported_vertical _ _ _ (by decide), closed_vertical _ _⟩ ⟨hs,hc⟩ ⟨hw,cw⟩
