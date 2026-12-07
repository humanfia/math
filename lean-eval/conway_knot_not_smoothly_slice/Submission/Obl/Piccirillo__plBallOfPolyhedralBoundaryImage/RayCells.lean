-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RayCells.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.MeshRealization

open Set Filter Geometry LeanEval.KnotTheory
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

/-- All positive rays through a set, together with their common endpoint. -/
def rays (S : Set R3) : Set R3 := {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, t • y = x}

theorem rays_self {S : Set R3} : S ⊆ rays S := fun x hx => ⟨1,zero_le_one,x,hx,one_smul _ _⟩

theorem rays_zero {S : Set R3} (hs : S.Nonempty) : 0 ∈ rays S :=
  ⟨0,le_rfl,hs.choose,hs.choose_spec,zero_smul _ _⟩

theorem rays_smul {S : Set R3} {x : R3} (hx : x ∈ rays S) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ rays S := by
  obtain ⟨b,hb,y,hy,rfl⟩ := hx
  exact ⟨a*b,mul_nonneg ha hb,y,hy,(smul_smul ..).symm⟩

theorem rays_convex {S : Set R3} (hs : Convex ℝ S) : Convex ℝ (rays S) := by
  rintro _ ⟨s,hsp,x,hx,rfl⟩ _ ⟨t,htp,y,hy,rfl⟩ a b ha hb _
  rw [smul_smul,smul_smul]
  let c := a*s+b*t
  have hap := mul_nonneg ha hsp
  have hbp := mul_nonneg hb htp
  have hc : 0 ≤ c := add_nonneg hap hbp
  rcases hc.eq_or_lt with hz | hp
  · have h₁ : a*s = 0 := by dsimp [c] at hz; linarith
    have h₂ : b*t = 0 := by dsimp [c] at hz; linarith
    rw [h₁,h₂,zero_smul,zero_smul,add_zero]
    exact rays_zero ⟨x,hx⟩
  refine ⟨c,hc,_,hs hx hy (div_nonneg hap hc) (div_nonneg hbp hc)
    (by rw [← add_div,show a*s+b*t = c from rfl,div_self hp.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

/-- A linear map scaling the individual generating rays by positive factors
maps their whole cone into itself. -/
theorem preserves_rays (s : Finset R3) (L : R3 →ₗ[ℝ] R3)
    (h : ∀ v ∈ s, ∃ t : ℝ, 0 ≤ t ∧ L v = t • v) :
    MapsTo L (rays (convexHull ℝ (s : Set R3))) (rays (convexHull ℝ (s : Set R3))) := by
  let C := rays (convexHull ℝ (s : Set R3))
  have hsub : (s : Set R3) ⊆ L ⁻¹' C := by
    intro v hv
    obtain ⟨r,hr,he⟩ := h v hv
    change L v ∈ C
    rw [he]
    exact rays_smul (rays_self (subset_convexHull ℝ _ hv)) hr
  have hC := convexHull_min hsub ((rays_convex (convex_convexHull ℝ (s : Set R3))).linear_preimage L)
  rintro _ ⟨r,hr,y,hy,rfl⟩
  rw [map_smul]
  exact rays_smul (hC hy) hr

/-- Normalize a nonzero vector to the frontier of a reference convex body. -/
noncomputable def direction (D : Set R3) (x : R3) := (gauge D x)⁻¹ • x

variable {D : Set R3} (hc : IsCompact D) (hv : Convex ℝ D) (h0 : D ∈ 𝓝 (0:R3))

include hc h0 in
theorem gauge_positive {x : R3} (hx : x ≠ 0) : 0 < gauge D x :=
  (gauge_pos (absorbent_nhds_zero h0) (hc.isVonNBounded ℝ)).mpr hx

include hc hv h0 in
theorem direction_mem {x : R3} (hx : x ≠ 0) : direction D x ∈ frontier D := by
  have hp := gauge_positive hc h0 hx
  apply (gauge_eq_one_iff_mem_frontier hv h0).mp
  rw [direction,gauge_smul_of_nonneg (inv_nonneg.mpr hp.le),smul_eq_mul,inv_mul_cancel₀ hp.ne']

include hc h0 in
theorem rescale_direction {x : R3} (hx : x ≠ 0) : gauge D x • direction D x = x :=
  smul_inv_smul₀ (gauge_positive hc h0 hx).ne' _

include hv h0 in
theorem direction_of_ray {S : Set R3} (hs : S ⊆ frontier D) {x : R3} (hx : x ≠ 0) (hr : x ∈ rays S) :
    direction D x ∈ S := by
  obtain ⟨t,ht,y,hy,rfl⟩ := hr
  have hp : t ≠ 0 := fun he => hx (he ▸ zero_smul _ _)
  have he := (gauge_eq_one_iff_mem_frontier hv h0).mpr (hs hy)
  simpa only [direction,gauge_smul_of_nonneg ht,smul_eq_mul,he,mul_one,inv_smul_smul₀ hp] using hy

include hc hv h0 in
theorem isClosed_rays {S : Set R3} (hs : S ⊆ frontier D) (hS : IsClosed S) (hn : S.Nonempty) :
    IsClosed (rays S) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have hne : x ≠ 0 := fun e => hx (e ▸ rays_zero hn)
  have hp := gauge_positive hc h0 hne
  have hdir : direction D x ∉ S := fun h => hx ⟨_,hp.le,_,h,rescale_direction hc h0 hne⟩
  have cg : ContinuousAt (direction D) x :=
    ((continuous_gauge hv h0).continuousAt.inv₀ hp.ne').smul continuousAt_id
  filter_upwards [isOpen_compl_singleton.mem_nhds hne,cg (hS.isOpen_compl.mem_nhds hdir)] with y hy hyS
  exact fun h => hyS (direction_of_ray hv h0 hs hy h)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
