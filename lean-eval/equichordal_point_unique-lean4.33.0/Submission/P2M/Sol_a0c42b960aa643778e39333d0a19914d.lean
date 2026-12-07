import Submission.P2M.Context_2906204ab0694c2c919399da58c5dbd7
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
                                      
                                     
                                                    

open Topology Filter

theorem _root_.P2M_Sol_a0c42b960aa643778e39333d0a19914d.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ L : E →L[ℂ] ℂ,
      (¬ ∀ᶠ z in 𝓝 a, L (f z) = L (f a)) ∧
      analyticOrderAt (fun z => L (f z) - L (f a)) a =
        analyticOrderAt (fun z => f z - f a) a := by
  have hfsub : AnalyticAt ℂ (fun z => f z - f a) a := hf.sub analyticAt_const
  have hnotzero : ¬ ∀ᶠ z in 𝓝 a, f z - f a = 0 := by
    simpa only [sub_eq_zero] using hnonconst
  obtain ⟨n, u, hu, hu0, hfactor⟩ :=
    hfsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnotzero
  have horder : analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) :=
    hfsub.analyticOrderAt_eq_natCast.mpr ⟨u, hu, hu0, hfactor⟩
  obtain ⟨L, hLu⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hu0
  have hg : AnalyticAt ℂ (fun z => L (f z)) a := (L.analyticAt _).comp hf
  have hgu : AnalyticAt ℂ (fun z => L (u z)) a := (L.analyticAt _).comp hu
  have hgfactor : ∀ᶠ z in 𝓝 a,
      L (f z) - L (f a) = (z - a) ^ n • L (u z) := by
    filter_upwards [hfactor] with z hz
    rw [← map_sub, hz, map_smul]
  have hgorder : analyticOrderAt (fun z => L (f z) - L (f a)) a = (n : ℕ∞) :=
    (hg.sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
      ⟨fun z => L (u z), hgu, hLu, hgfactor⟩
  refine ⟨L, ?_, hgorder.trans horder.symm⟩
  intro h
  have hzero : analyticOrderAt (fun z => L (f z) - L (f a)) a = ⊤ :=
    analyticOrderAt_eq_top.mpr (h.mono fun z hz => sub_eq_zero.mpr hz)
  rw [hgorder] at hzero
  exact ENat.natCast_ne_top n hzero

