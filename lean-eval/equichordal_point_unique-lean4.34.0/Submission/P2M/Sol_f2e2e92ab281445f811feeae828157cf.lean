import Submission.P2M.Context_2c514715092942769f512210854a2382
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_holomorphic_iff_local_lifts
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_descent_to_manifold_of_open_analytic_surjection
                                                                                      
                                                                                                    

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (q : X → Y) (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q)
    (hopen : IsOpenQuotientMap q)
    (n : ℕ) (f : X → CP n) (p : Y → CP n)
    (hf : HasLocalHolomorphicProjectiveLifts n f) (hcomm : p ∘ q = f) :
    HasLocalHolomorphicProjectiveLifts n p := by
  obtain ⟨C, hm, hchar⟩ := complexProjective_holomorphic_iff_local_lifts n
  let := C
  let := hm
  have hfa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin n → ℂ) ω f := (hchar f).mpr hf
  obtain ⟨u, ⟨hu, hue⟩, _⟩ := holomorphic_descent_to_manifold_of_open_analytic_surjection
    q hq hopen f hfa (fun x y hxy =>
      (congrFun hcomm x).symm.trans ((congrArg p hxy).trans (congrFun hcomm y)))
  have hup : u = p := by
    funext y
    obtain ⟨x, rfl⟩ := hopen.surjective y
    exact (congrFun hue x).trans (congrFun hcomm x).symm
  exact (hchar p).mp (hup ▸ hu)

