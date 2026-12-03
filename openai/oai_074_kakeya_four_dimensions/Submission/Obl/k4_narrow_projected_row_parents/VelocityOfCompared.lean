import Submission.Obl.k4_narrow_projected_row_parents.CodeScales
import Submission.Obl.k4_narrow_projected_row_parents.SlopeLists
import Submission.Obl.k4_narrow_projected_row_parents.VelocityGlue

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Filter
open Submission.Obl.k4_general_parent_projected_layers
open Submission.Obl.k4_general_parent_projected_layers.PreparedModel

variable {α : Type} [MeasurableSpace α]

/-- The finite comparison outputs yield the velocity-list input of Row once
all scale inequalities hold eventually. -/
theorem velocityLists_of_compared_variable_major (cfg : Model α) (hv : Model.Valid cfg)
    {R s r mesh e : ℝ} (K₀ Hβ q' χ m : ℕ → ℝ)
    (hK₀ : ∀ k, 1 ≤ K₀ k) (hK₀sub : Model.Subpow cfg.N K₀)
    (n : ℕ → ℕ) (C : (k : ℕ) → Fin (n k) → Set α) (vel : (k : ℕ) → Fin (n k) → ℝ)
    (hvel : ∀ k i, ∀ l ∈ C k i, |cfg.b k l 4 - vel k i| ≤ Hβ k)
    (hat : ∀ᶠ k in atTop,
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k r ∧
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k s)
    (hnest : ∀ᶠ k in atTop, ∀ i : Fin (cfg.n k r), ∃ h : Fin (cfg.n k s),
      cfg.A k r i ⊆ cfg.A k s h ∧
      (Model.prepared cfg).block k r i ⊆ (Model.prepared cfg).block k s h)
    (hmesh : ∀ᶠ k in atTop, ComparisonMeshBounds (Model.parameters cfg) (Model.prepared cfg)
      k r (cfg.N k ^ (-mesh)) (cfg.N k ^ (-e)) (q' k) (χ k)
      (cfg.N k ^ (-cfg.ℓ * s)) (m k) (Hβ k))
    (hcmp : ∃ᶠ k in atTop, Nonempty (Compared (Model.prepared cfg) k s (C k)
      (q' k) (χ k) (cfg.N k ^ (-cfg.ℓ * s)) (m k) (K₀ k))) :
    VelocityLists cfg r mesh e := by
  let M : ℕ → ℝ := fun k => 20736 * K₀ k * cfg.K k ^ 2
  have hK := hv.subpower.1
  have hMge : ∀ k, K₀ k ≤ M k := by
    intro k
    have hK2 : 1 ≤ cfg.K k ^ 2 := one_le_pow₀ (hK k)
    have hK₀p : 0 ≤ K₀ k := zero_le_one.trans (hK₀ k)
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left hK2 hK₀p]
  refine ⟨M, fun k => (hK₀ k).trans (hMge k), ?_, ?_⟩
  · have hN : ∀ k, 1 ≤ cfg.N k := fun k => by linarith [hv.scale k]
    have hconst := Submission.Obl.k4_discrete_of_terminal_charts.subpower_const
      hv.scale_limit 20736
    have hNp : ∀ k, 0 < cfg.N k := fun k => by linarith [hv.scale k]
    have hK₀0 : ∀ k, 0 ≤ K₀ k := fun k => zero_le_one.trans (hK₀ k)
    have hK0 : ∀ k, 0 ≤ cfg.K k := fun k => zero_le_one.trans (hK k)
    have hleft := Submission.Obl.k4_discrete_of_terminal_charts.subpower_mul
      hNp (fun _ => by norm_num) hK₀0 hconst hK₀sub
    exact Submission.Obl.k4_discrete_of_terminal_charts.subpower_mul hNp
      (fun k => mul_nonneg (by norm_num) (hK₀0 k)) (fun k => sq_nonneg (cfg.K k)) hleft
      (Submission.Obl.k4_discrete_of_terminal_charts.subpower_pow hN hK0 hv.subpower.2 2)
  · refine (hcmp.and_eventually ((hat.and hnest).and hmesh)).mono ?_
    rintro k ⟨⟨cmp⟩, ⟨⟨hatr, hats⟩, hn⟩, hb⟩
    obtain ⟨Gl, hGl, hmass, hlists⟩ := lists_of_compared (Model.parameters cfg)
      (Model.parameters_valid hv) (Model.prepared cfg) k (Model.prepared_valid hv).1
      hatr hats hn (hvel k) cmp (zero_le_one.trans (hK₀ k))
      hb.xi_pos hb.time_pos hb.major_pos hb.slope_pos hb.area_eq hb.error_pos
      hb.time_mesh hb.intercept_mesh hb.velocity_mesh hb.parent_slope hb.slope_mesh
      hb.parent_area hb.area_mesh hb.normalized_error hb.unit_mesh
    refine ⟨Gl, hGl, le_trans ?_ hmass, ?_⟩
    · apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (by linarith [hK₀ k]) (hMge k)
    · intro Q
      obtain ⟨L, hL, hm⟩ := hlists Q
      refine ⟨L, ?_, hm⟩
      intro c w
      convert hL c w using 1 <;> dsimp [M, Model.parameters] <;> ring

/-- The power-major-mesh specialization of the finite comparison wrapper. -/
theorem velocityLists_of_compared (cfg : Model α) (hv : Model.Valid cfg)
    {R s r mesh e chiExp : ℝ} (K₀ Hβ q' m : ℕ → ℝ)
    (hK₀ : ∀ k, 1 ≤ K₀ k) (hK₀sub : Model.Subpow cfg.N K₀)
    (n : ℕ → ℕ) (C : (k : ℕ) → Fin (n k) → Set α) (vel : (k : ℕ) → Fin (n k) → ℝ)
    (hvel : ∀ k i, ∀ l ∈ C k i, |cfg.b k l 4 - vel k i| ≤ Hβ k)
    (hat : ∀ᶠ k in atTop,
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k r ∧
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k s)
    (hnest : ∀ᶠ k in atTop, ∀ i : Fin (cfg.n k r), ∃ h : Fin (cfg.n k s),
      cfg.A k r i ⊆ cfg.A k s h ∧
      (Model.prepared cfg).block k r i ⊆ (Model.prepared cfg).block k s h)
    (hmesh : ∀ᶠ k in atTop, ComparisonMeshBounds (Model.parameters cfg) (Model.prepared cfg)
      k r (cfg.N k ^ (-mesh)) (cfg.N k ^ (-e)) (q' k) (cfg.N k ^ (-chiExp))
      (cfg.N k ^ (-cfg.ℓ * s)) (m k) (Hβ k))
    (hcmp : ∃ᶠ k in atTop, Nonempty (Compared (Model.prepared cfg) k s (C k)
      (q' k) (cfg.N k ^ (-chiExp)) (cfg.N k ^ (-cfg.ℓ * s)) (m k) (K₀ k))) :
    VelocityLists cfg r mesh e := by
  exact velocityLists_of_compared_variable_major cfg hv K₀ Hβ q'
    (fun k => cfg.N k ^ (-chiExp)) m hK₀ hK₀sub n C vel hvel hat hnest hmesh hcmp

/-- On a fixed exponent sequence, only the dense comparison outputs and the
comparison-area exponent are needed; the original atlas supplies everything else. -/
theorem velocityLists_of_compared_exponent (cfg : Model α) (hv : Model.Valid cfg)
    {s r B D e mesh chiExp : ℝ} (hs : 0 < s) (hsr : s < r) (hrU : r ≤ cfg.U)
    (he : 0 < e) (hDs : cfg.ℓ * s ≤ D) (hD : D < (cfg.κ + cfg.ℓ) * r)
    (hmeshD : D < mesh) (hmeshChi : chiExp < mesh)
    (hgap : e + cfg.ℓ * r < B) (hmesh : e + cfg.ℓ * r < mesh)
    (K₀ H β q' m : ℕ → ℝ) (hK₀ : ∀ k, 1 ≤ K₀ k) (hK₀sub : Model.Subpow cfg.N K₀)
    (hH : ∀ k, 1 ≤ H k) (hHsub : Model.Subpow cfg.N H)
    (n : ℕ → ℕ) (C : (k : ℕ) → Fin (n k) → Set α) (vel : (k : ℕ) → Fin (n k) → ℝ)
    (hvel : ∀ k i, ∀ l ∈ C k i, |cfg.b k l 4 - vel k i| ≤ 2 * H k * β k)
    (hm : ∀ k, m k = q' k * cfg.N k ^ (-cfg.ℓ * s))
    (hmlower : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, cfg.N k ^ (-D - δ) ≤ m k)
    (hβ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, β k ≤ cfg.N k ^ (-B + δ))
    (hcmp : ∃ᶠ k in atTop, Nonempty (Compared (Model.prepared cfg) k s (C k)
      (q' k) (cfg.N k ^ (-chiExp)) (cfg.N k ^ (-cfg.ℓ * s)) (m k) (K₀ k))) :
    VelocityLists cfg r mesh e := by
  let R : ℝ := 2 + s⁻¹
  have hsinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hR : 1 < R := by dsimp [R]; linarith
  have hRs : R⁻¹ ≤ s := by
    have h : s⁻¹ ≤ R := by dsimp [R]; linarith
    simpa only [inv_inv] using inv_anti₀ hsinv h
  have ha := Model.prepared_valid hv
  have hat : ∀ᶠ k in atTop,
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k r ∧
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k s := by
    filter_upwards [ha.2.2.1 R hR] with k hk
    exact ⟨hk r (hRs.trans hsr.le) hrU, hk s hRs (hsr.le.trans hrU)⟩
  have hnest : ∀ᶠ k in atTop, ∀ i : Fin (cfg.n k r), ∃ h : Fin (cfg.n k s),
      cfg.A k r i ⊆ cfg.A k s h ∧
      (Model.prepared cfg).block k r i ⊆ (Model.prepared cfg).block k s h := by
    filter_upwards [ha.2.2.2 R hR] with k hk
    exact hk s r hRs hsr hrU
  have hmeshnum := eventually_comparison_mesh_bounds (Model.parameters cfg)
    (Model.parameters_valid hv) (Model.prepared cfg) hs hsr he hDs hD hmeshD hmeshChi hgap hmesh
    (hat.mono fun _ hk => hk.1) H β q' m hH hHsub hm hmlower hβ
  exact velocityLists_of_compared cfg hv K₀ (fun k => 2 * H k * β k) q' m hK₀ hK₀sub
    n C vel hvel hat hnest hmeshnum hcmp

/-- On a fixed exponent sequence, only the dense comparison outputs and the
comparison-area exponent are needed; the original atlas supplies everything else. -/
theorem velocityLists_of_compared_exponent_variable_major (cfg : Model α) (hv : Model.Valid cfg)
    {s r B D e mesh chiExp : ℝ} (hs : 0 < s) (hsr : s < r) (hrU : r ≤ cfg.U)
    (he : 0 < e) (hDs : cfg.ℓ * s ≤ D) (hD : D < (cfg.κ + cfg.ℓ) * r)
    (hmeshD : D < mesh) (hmeshChi : chiExp < mesh)
    (hgap : e + cfg.ℓ * r < B) (hmesh : e + cfg.ℓ * r < mesh)
    (K₀ H β q' χ m : ℕ → ℝ) (hK₀ : ∀ k, 1 ≤ K₀ k) (hK₀sub : Model.Subpow cfg.N K₀)
    (hH : ∀ k, 1 ≤ H k) (hHsub : Model.Subpow cfg.N H)
    (n : ℕ → ℕ) (C : (k : ℕ) → Fin (n k) → Set α) (vel : (k : ℕ) → Fin (n k) → ℝ)
    (hvel : ∀ k i, ∀ l ∈ C k i, |cfg.b k l 4 - vel k i| ≤ 2 * H k * β k)
    (hm : ∀ k, m k = q' k * cfg.N k ^ (-cfg.ℓ * s))
    (hmlower : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, cfg.N k ^ (-D - δ) ≤ m k)
    (hβ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, β k ≤ cfg.N k ^ (-B + δ))
    (hχ : ∀ᶠ k in atTop, cfg.N k ^ (-chiExp) ≤ χ k)
    (hcmp : ∃ᶠ k in atTop, Nonempty (Compared (Model.prepared cfg) k s (C k)
      (q' k) (χ k) (cfg.N k ^ (-cfg.ℓ * s)) (m k) (K₀ k))) :
    VelocityLists cfg r mesh e := by
  let R : ℝ := 2 + s⁻¹
  have hsinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hR : 1 < R := by dsimp [R]; linarith
  have hRs : R⁻¹ ≤ s := by
    have h : s⁻¹ ≤ R := by dsimp [R]; linarith
    simpa only [inv_inv] using inv_anti₀ hsinv h
  have ha := Model.prepared_valid hv
  have hat : ∀ᶠ k in atTop,
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k r ∧
      (Model.prepared cfg).AtlasAt (Model.parameters cfg) R k s := by
    filter_upwards [ha.2.2.1 R hR] with k hk
    exact ⟨hk r (hRs.trans hsr.le) hrU, hk s hRs (hsr.le.trans hrU)⟩
  have hnest : ∀ᶠ k in atTop, ∀ i : Fin (cfg.n k r), ∃ h : Fin (cfg.n k s),
      cfg.A k r i ⊆ cfg.A k s h ∧
      (Model.prepared cfg).block k r i ⊆ (Model.prepared cfg).block k s h := by
    filter_upwards [ha.2.2.2 R hR] with k hk
    exact hk s r hRs hsr hrU
  have hmeshnum := eventually_comparison_mesh_bounds (Model.parameters cfg)
    (Model.parameters_valid hv) (Model.prepared cfg) hs hsr he hDs hD hmeshD hmeshChi hgap hmesh
    (hat.mono fun _ hk => hk.1) H β q' m hH hHsub hm hmlower hβ
  have hmeshnum' := hmeshnum.and hχ |>.mono fun k hk => hk.1.mono_major hk.2
  exact velocityLists_of_compared_variable_major cfg hv K₀ (fun k => 2 * H k * β k) q' χ m hK₀ hK₀sub
    n C vel hvel hat hnest hmeshnum' hcmp

end Submission.Obl.k4_narrow_projected_row_parents
