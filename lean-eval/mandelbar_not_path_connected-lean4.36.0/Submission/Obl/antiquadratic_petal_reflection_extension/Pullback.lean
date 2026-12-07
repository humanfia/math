import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.RootTransform

-- v4.36 port: noncomputable section
noncomputable section


open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

/-- The two-chart description of the antiholomorphic double cover. -/
structure Cover (U : Set ℂ) (T : ℂ → ℂ) (v : ℂ) where
  a : Bihol U D
  b : Bihol U D
  mem_v : v ∈ U
  zero : b.f v = 0
  maps : MapsTo T U U
  eq_sq : ∀ w ∈ U, b.f (T w) = conj (a.f w) ^ 2

namespace Bihol

variable {P Q P' Q' : Set ℂ}

def cast (e : Bihol P Q) (hP : P = P') (hQ : Q = Q') : Bihol P' Q' where
  f := e.f
  g := e.g
  open_source := hP ▸ e.open_source
  open_target := hQ ▸ e.open_target
  maps := hP ▸ hQ ▸ e.maps
  inv_maps := hP ▸ hQ ▸ e.inv_maps
  left := hP ▸ e.left
  right := hQ ▸ e.right
  analytic := hP ▸ e.analytic
  inv_analytic := hQ ▸ e.inv_analytic

end Bihol

/-- Pull back a disc chart centered at the unique critical value. -/
lemma pullback_chart {U P : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    (C : Cover U T v) (r : Bihol P D) (hPU : P ⊆ U) (hv : v ∈ P) (hrv : r.f v = 0) :
    ∃ s : Bihol (U ∩ T ⁻¹' P) D,
      ∀ w ∈ U ∩ T ⁻¹' P, s.f w ^ 2 = conj (r.f (T w)) := by
  have hrg0 : r.g 0 = v := by rw [← hrv]; exact r.left v hv
  let f : ℂ → ℂ := fun z => conj (C.b.f (r.g (conj z)))
  have hfa : AnalyticOnNhd ℂ f D := by
    intro z hz
    exact analyticAt_reflected ((C.b.analytic _ (hPU (r.inv_maps (conj_mem_D hz)))).comp
      (r.inv_analytic _ (conj_mem_D hz)))
  have hfm : MapsTo f D D := fun z hz =>
    conj_mem_D (C.b.maps (hPU (r.inv_maps (conj_mem_D hz))))
  have hfi : InjOn f D := by
    intro z hz w hw he
    apply (starRingEnd ℂ).injective
    apply r.inv_inj (conj_mem_D hz) (conj_mem_D hw)
    apply C.b.inj (hPU (r.inv_maps (conj_mem_D hz))) (hPU (r.inv_maps (conj_mem_D hw)))
    exact (starRingEnd ℂ).injective he
  have hf0 : f 0 = 0 := by simp [f, hrg0, C.zero]
  obtain ⟨G, hGa, hGi, hGs, hGimage⟩ := sqrt_transform hfa hfi hf0
  have hGm : MapsTo G D D := by
    intro z hz
    apply mem_D_of_sq
    rw [hGs z hz]
    exact hfm (sq_mem_D hz)
  let j : ℂ → ℂ := C.a.g ∘ G
  have hja : AnalyticOnNhd ℂ j D := C.a.inv_analytic.comp hGa hGm
  have hji : InjOn j D := C.a.inv_inj.comp hGi hGm
  have hjm : MapsTo j D U := C.a.inv_maps.comp hGm
  have hTj : ∀ z ∈ D, T (j z) = r.g (conj (z ^ 2)) := by
    intro z hz
    apply C.b.inj (C.maps (hjm hz)) (hPU (r.inv_maps (conj_mem_D (sq_mem_D hz))))
    rw [C.eq_sq _ (hjm hz)]
    change conj (C.a.f (C.a.g (G z))) ^ 2 = _
    rw [C.a.right _ (hGm hz), ← map_pow, hGs z hz]
    simp only [f, conj_conj]
  have hjimage : j '' D = U ∩ T ⁻¹' P := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨hjm hz, ?_⟩
      change T (j z) ∈ P
      rw [hTj z hz]
      exact r.inv_maps (conj_mem_D (sq_mem_D hz))
    · intro w hw
      have haw : C.a.f w ∈ G '' D := by
        rw [hGimage]
        refine ⟨conj (r.f (T w)), conj_mem_D (r.maps hw.2), ?_⟩
        dsimp [f]
        rw [conj_conj, r.left _ hw.2, C.eq_sq _ hw.1, ← map_pow, conj_conj]
      obtain ⟨z, hz, hzw⟩ := haw
      refine ⟨z, hz, ?_⟩
      change C.a.g (G z) = w
      rw [hzw, C.a.left _ hw.1]
  let e := (Bihol.ofInj isOpen_ball j hja hji).cast rfl hjimage
  refine ⟨e.symm, ?_⟩
  intro w hw
  have hz : e.g w ∈ D := e.inv_maps hw
  have hi : j (e.g w) = w := e.right w hw
  have he : r.f (T w) = conj (e.g w ^ 2) := by
    calc r.f (T w) = r.f (T (j (e.g w))) := by rw [hi]
      _ = conj (e.g w ^ 2) := by rw [hTj _ hz, r.right _ (conj_mem_D (sq_mem_D hz))]
  change e.g w ^ 2 = conj (r.f (T w))
  rw [he, conj_conj]

end Submission.Obl.antiquadratic_petal_reflection_extension
