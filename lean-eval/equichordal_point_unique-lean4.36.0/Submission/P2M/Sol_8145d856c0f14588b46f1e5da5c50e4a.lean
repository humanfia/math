import Submission.P2M.Context_8b78fc0b972c4e17ba6777c18e7f3be3
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.Basic
                                         
                                   

open Filter Topology Set Function

theorem _root_.P2M_Sol_8145d856c0f14588b46f1e5da5c50e4a.solution {X Q Z Y A : Type*}
    [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace Z]
    [TopologicalSpace Y] [TopologicalSpace A] [Nonempty X]
    (q : X → Q) (s : X → Z) (τ : Q → Y) (ρ : Z → Y)
    (hτ : Continuous τ) (hρ : IsLocalHomeomorph ρ)
    (e : X ≃ₜ {v : Q × Z // τ v.1 = ρ v.2})
    (he : ∀ x, (e x).val = (q x, s x))
    (F : A → Q) (l : Filter A)
    (hF : ∀ᶠ a in l, ContinuousAt F a)
    (z : Z) (hlimit : Tendsto (τ ∘ F) l (𝓝 (ρ z))) :
    ∃ L : A → X,
      (∀ᶠ a in l, ContinuousAt L a ∧ q (L a) = F a) ∧
      Tendsto (s ∘ L) l (𝓝 z) := by
  classical
  obtain ⟨j, hz, hj⟩ := hρ z
  have htarget : ρ z ∈ j.target := by rw [hj]; exact j.map_source hz
  let U : Set Q := τ ⁻¹' j.target
  have hU : IsOpen U := j.open_target.preimage hτ
  let σ : U → X := fun v => e.symm
    ⟨(v.val, j.symm (τ v.val)), by rw [hj]; exact (j.right_inv v.property).symm⟩
  have hσ : Continuous σ := e.symm.continuous.comp
    ((continuous_subtype_val.prodMk
      (j.continuousOn_symm.comp_continuous (hτ.comp continuous_subtype_val)
        (fun v => v.property))).subtype_mk _)
  have hσq (v : U) : q (σ v) = v.val := by
    have h := congrArg (fun w : Q × Z => w.1) (he (σ v))
    simpa [σ] using h.symm
  have hσs (v : U) : s (σ v) = j.symm (τ v.val) := by
    have h := congrArg (fun w : Q × Z => w.2) (he (σ v))
    simpa [σ] using h.symm
  let L : A → X := fun a => if ha : F a ∈ U then σ ⟨F a, ha⟩
    else Classical.choice ‹Nonempty X›
  have hFU : ∀ᶠ a in l, F a ∈ U := hlimit (j.open_target.mem_nhds htarget)
  have hcont : ∀ᶠ a in l, ContinuousAt L a ∧ q (L a) = F a := by
    filter_upwards [hF, hFU] with a hFa ha
    have hLa : L a = σ ⟨F a, ha⟩ := dif_pos ha
    refine ⟨?_, by rw [hLa, hσq]⟩
    have hnear : ∀ᶠ b in 𝓝 a, F b ∈ U := hFa (hU.mem_nhds ha)
    apply ContinuousAt.congr_of_eventuallyEq ?_ (show L =ᶠ[𝓝 a]
      fun b => σ ⟨F (if F b ∈ U then b else a), by split_ifs with hb <;> assumption⟩ from ?_)
    · have hbase : ContinuousAt (fun b => F (if F b ∈ U then b else a)) a :=
        hFa.congr_of_eventuallyEq (by
          filter_upwards [hnear] with b hb
          simp only [if_pos hb])
      exact hσ.continuousAt.comp (hbase.codRestrict _)
    · filter_upwards [hnear] with b hb
      simp only [L, dif_pos hb, if_pos hb]
  refine ⟨L, hcont, ?_⟩
  have hjs : Tendsto (j.symm ∘ τ ∘ F) l (𝓝 z) := by
    have h := (j.continuousAt_symm htarget).tendsto.comp hlimit
    have hjz : j.symm (ρ z) = z := by rw [hj]; exact j.left_inv hz
    simpa only [hjz] using h
  apply hjs.congr'
  filter_upwards [hFU] with a ha
  simp only [comp_apply, L, dif_pos ha, hσs]

