import Submission.P2M.Context_36f0a6a3f1e7438ea5aac20835b8d0b1
import Submission.Theorems.Thm_Geometry_Equichordal_cartesianProjectiveArrow_source_localHomeomorph_affine
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Mathlib.Tactic
                                                                                               
                                                                          
                     

open Geometry.Equichordal Set Filter Topology Function

theorem _root_.P2M_Sol_cb9b82d6aaf1429f99a88a21587cbcc4.solution {M : Type*} [TopologicalSpace M]
    (b : ℂ) (P : M → Fin 3 → ℂ) (s : M → CP2) (hs : Continuous s)
    (hsource : ∀ x (h : P x ≠ 0), s x = projectivizeVector 2 (P x) h)
    (x : M) (hheight : ¬ ∀ᶠ y in 𝓝 x, P y 2 = 0)
    (q : CP2)
    (hregular : ∃ v : ℂ × ℂ, s x = affineToCP2 v ∧ affineDiscriminant b v ≠ 0)
    (hrel : CartesianProjectiveRelation b (s x) q) :
    (x, q) ∈ closure {v : M × CP2 |
      P v.1 2 ≠ 0 ∧ (P v.1 0 - b * P v.1 2) ^ 2 + P v.1 1 ^ 2 ≠ 0 ∧
        CartesianProjectiveRelation b (s v.1) v.2} := by
  classical
  let a : CartesianProjectiveArrow b := ⟨(s x, q), hrel⟩
  obtain ⟨e, hae, he⟩ := cartesianProjectiveArrow_source_localHomeomorph_affine b a hregular
  have heax : e a = s x := by rw [← he]
  have ht : s x ∈ e.target := heax ▸ e.map_source hae
  have hi : e.symm (s x) = a := by rw [← heax]; exact e.left_inv hae
  have hn : ∀ᶠ y in 𝓝 x, s y ∈ e.target :=
    hs.continuousAt.eventually (e.open_target.mem_nhds ht)
  obtain ⟨haff, hcoord, _⟩ := cartesian_projective_affine_chart b
  have hf : Continuous (affineDiscriminant b) := by unfold affineDiscriminant; fun_prop
  have hsafe : ∀ᶠ y in 𝓝 x,
      s y ∈ affineToCP2 '' {v : ℂ × ℂ | affineDiscriminant b v ≠ 0} := by
    apply hs.continuousAt.eventually
    apply (haff.isOpenMap _ (isOpen_ne.preimage hf)).mem_nhds
    obtain ⟨v, hv, hd⟩ := hregular
    exact ⟨v, hd, hv.symm⟩
  let φ : M → M × CP2 := fun y => (y, (e.symm (s y)).val.2)
  have hinv : ContinuousAt (fun y => e.symm (s y)) x :=
    (e.symm.continuousAt ht).comp hs.continuousAt
  have hval : ContinuousAt (fun y => (e.symm (s y)).val) x :=
    continuous_subtype_val.continuousAt.comp hinv
  have hφ : ContinuousAt φ x :=
    continuousAt_id.prodMk (continuous_snd.continuousAt.comp hval)
  have hφx : φ x = (x, q) := by dsimp [φ]; rw [hi]
  have hfreq : ∃ᶠ y in 𝓝 x, P y 2 ≠ 0 := by simpa using hheight
  have hgood : ∃ᶠ y in 𝓝 x,
      P (φ y).1 2 ≠ 0 ∧
      (P (φ y).1 0 - b * P (φ y).1 2) ^ 2 + P (φ y).1 1 ^ 2 ≠ 0 ∧
      CartesianProjectiveRelation b (s (φ y).1) (φ y).2 := by
    apply (hfreq.and_eventually (hn.and hsafe)).mono
    rintro y ⟨hy, hyt, v, hdv, hv⟩
    have hP0 : P y ≠ 0 := fun hz => hy (congrFun hz 2)
    have hrat : (P y 0 / P y 2, P y 1 / P y 2) = v := by
      apply haff.injective
      exact (hcoord (P y) hP0 hy).symm.trans ((hsource y hP0).symm.trans hv.symm)
    have hhom : (P y 0 - b * P y 2) ^ 2 + P y 1 ^ 2 =
        P y 2 ^ 2 * affineDiscriminant b (P y 0 / P y 2, P y 1 / P y 2) := by
      unfold affineDiscriminant
      field_simp
    have hD : (P y 0 - b * P y 2) ^ 2 + P y 1 ^ 2 ≠ 0 := by
      rw [hhom, hrat]
      exact mul_ne_zero (pow_ne_zero _ hy) hdv
    have hfirst : (e.symm (s y)).val.1 = s y := by
      change (fun a : CartesianProjectiveArrow b => a.val.1) (e.symm (s y)) = s y
      rw [he]
      exact e.right_inv hyt
    refine ⟨hy, hD, ?_⟩
    have hr := (e.symm (s y)).property
    rw [hfirst] at hr
    exact hr
  apply mem_closure_iff_frequently.mpr
  have hlim : Tendsto φ (𝓝 x) (𝓝 (x, q)) := hφx ▸ hφ.tendsto
  exact hlim.frequently hgood

