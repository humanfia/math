import Submission.Obl.Piccirillo__parametrizePlanarMultisection.Covering
import Submission.Obl.Piccirillo__parametrizePlanarMultisection.Orientation
import Submission.Obl.Piccirillo__parametrizePlanarMultisection.SheetGerms

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Submission.Lib.BandWordCover Set Function Filter Metric
open scoped ContDiff Topology

/-- The hypotheses on the sheets with a particular choice of the exceptional
set. Compactness and connectedness can be treated separately on pieces. -/
structure CoverAtlas (n : ℕ) (S : Set (ℂ × ℂ)) (V : Finset ℂ) : Prop where
  closed : IsClosed S
  bound : ∀ x ∈ S, ‖x.1‖ ≤ 1
  interior : ∀ a ∈ V, ‖a‖ < 1
  square : ∀ a ∈ V, SquareAt n S a
  graphs : ∀ z, ‖z‖ ≤ 1 → z ∉ V → GraphsAt n S z

theorem cover_atlas {n r : ℕ} {S : Set (ℂ × ℂ)} (h : SimpleCover n r S) :
    ∃ V : Finset ℂ, V.card = r ∧ CoverAtlas n S V := by
  obtain ⟨V,card,sq,gr⟩ := h.charts
  exact ⟨V,card,h.compact.isClosed,fun x hx => (h.bounds x hx).1,
    fun a ha => (sq a ha).1,fun a ha => (sq a ha).2,gr⟩

def regularBase (V : Finset ℂ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ z ∉ V}

def CoverAtlas.proj {n : ℕ} {S : Set (ℂ × ℂ)} {V : Finset ℂ} (A : CoverAtlas n S V)
    (u : regularPart S V) : regularBase V := ⟨u.val.1, A.bound u.val u.property.1, u.property.2⟩

theorem CoverAtlas.covering {n : ℕ} {S : Set (ℂ × ℂ)} {V : Finset ℂ} (A : CoverAtlas n S V) :
    IsCoveringMap A.proj := by
  let e : regularPart S V ≃ₜ Sheets S (regularBase V) := {
    toFun u := ⟨(A.proj u,u.val.2),u.property.1⟩
    invFun v := ⟨(v.val.1.val,v.val.2),v.property,v.val.1.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  exact (regular_covering (S := S) (B := regularBase V) (fun _ h => h.1)
    (fun z h => A.graphs z h.1 h.2)).comp_homeomorph e

theorem regularBase_locallyPathConnected (V : Finset ℂ) : LocallyPathConnectedSpace (regularBase V) := by
  let K := closedBall (0 : ℂ) 1
  let _ : LocallyPathConnectedSpace K := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let U : Set K := Subtype.val ⁻¹' (V : Set ℂ)ᶜ
  have ou : IsOpen U := V.finite_toSet.isClosed.isOpen_compl.preimage continuous_subtype_val
  let _ : LocallyPathConnectedSpace U := ou.locallyPathConnectedSpace
  let e : regularBase V ≃ₜ U := {
    toFun z := ⟨⟨z.val,mem_closedBall_zero_iff.mpr z.property.1⟩,z.property.2⟩
    invFun z := ⟨z.val.val,mem_closedBall_zero_iff.mp z.val.property,z.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.isOpenEmbedding.locallyPathConnectedSpace

theorem regularBase_pathConnected {V : Finset ℂ} (hin : ∀ a ∈ V, ‖a‖ < 1) :
    PathConnectedSpace (regularBase V) := by
  let _ := regularBase_locallyPathConnected V
  have pc := preconnected_sdiff_finite (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
    (isPreconnected_closedBall (x := (0 : ℂ)) (r := 1)) V (fun z hz =>
      closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (hin z hz)))
  have reg : regularBase V = closedBall 0 1 \ (V : Set ℂ) := by ext z; simp [regularBase]
  have iso : IsConnected (regularBase V) := ⟨⟨1,norm_one.le,fun h =>
    (lt_irrefl (1 : ℝ)) (by simpa only [norm_one] using hin 1 h)⟩,reg ▸ pc⟩
  let _ : ConnectedSpace (regularBase V) := isConnected_iff_connectedSpace.mp iso
  exact .of_locallyPathConnectedSpace

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
