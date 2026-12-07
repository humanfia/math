import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralPaths

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.KernelLift

open Module
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A B : End ℝ V} (e : V ≃ₗᵢ[ℝ] V) (inter : ∀ v, B (e v) = e (A v))

include inter in
theorem map_kernel (x : V) : e x ∈ B.ker ↔ x ∈ A.ker := by
  simp only [LinearMap.mem_ker,inter,EmbeddingLike.map_eq_zero_iff]

include inter in
theorem kernel_rank : finrank ℝ B.ker = finrank ℝ A.ker := by
  let T := (e.toLinearMap.comp A.ker.subtype).codRestrict B.ker (fun x => (map_kernel e inter x).mpr x.property)
  have inj : Function.Injective T := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  have onto : Function.Surjective T := by
    intro y
    obtain ⟨x,hx⟩ := e.surjective (y:V)
    exact ⟨⟨x,(map_kernel e inter x).mp (hx ▸ y.property)⟩,Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective T ⟨inj,onto⟩).finrank_eq.symm


end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.KernelLift
