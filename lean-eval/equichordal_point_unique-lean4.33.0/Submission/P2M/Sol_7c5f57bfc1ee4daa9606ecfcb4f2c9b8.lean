import Submission.P2M.Context_1d48df2332834eb5b4ab8568a3704fac
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_continuous_germ_pow
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_exists_scalar_projection_same_order
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_normal_form
                                                                          
                                                                                       
                                                                           

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_7c5f57bfc1ee4daa9606ecfcb4f2c9b8.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ → E) (h : ℂ → ℂ) (a : ℂ)
    (hg : AnalyticAt ℂ g (h a))
    (hgnonconst : ¬ ∀ᶠ w in 𝓝 (h a), g w = g (h a))
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt h z)
    (hcomp : AnalyticAt ℂ (g ∘ h) a) : AnalyticAt ℂ h a := by
  obtain ⟨L, hL, _⟩ := analyticAt_exists_scalar_projection_same_order g (h a) hg hgnonconst
  let s : ℂ → ℂ := fun w => L (g w)
  have hs : AnalyticAt ℂ s (h a) := (L.analyticAt _).comp hg
  have hsh : AnalyticAt ℂ (s ∘ h) a := (L.analyticAt _).comp hcomp
  obtain ⟨n, hn, _, e, he, _, he0, hea, heia, hepow⟩ :=
    analyticAt_local_power_normal_form s (h a) hs hL univ univ_mem
  have hmem : ∀ᶠ z in 𝓝 a, h z ∈ e.source :=
    hc.self_of_nhds.tendsto.eventually (e.open_source.mem_nhds he)
  let k : ℂ → ℂ := e ∘ h
  have hkcont : ∀ᶠ z in 𝓝 a, ContinuousAt k z := by
    filter_upwards [hc, hmem] with z hcz hz
    exact (hea (h z) hz).continuousAt.comp hcz
  have hkpow : AnalyticAt ℂ (fun z => k z ^ n) a := by
    apply (hsh.sub analyticAt_const).congr
    filter_upwards [hmem] with z hz
    change s (h z) - s (h a) = e (h z) ^ n
    rw [hepow _ hz, add_sub_cancel_left]
  have hk : AnalyticAt ℂ k a := analyticAt_of_continuous_germ_pow k a n hn hkcont hkpow
  have hki : AnalyticAt ℂ (e.symm ∘ k) a :=
    (heia (e (h a)) (e.map_source he)).comp (f := k) (x := a) hk
  apply hki.congr
  filter_upwards [hmem] with z hz
  exact e.left_inv hz

