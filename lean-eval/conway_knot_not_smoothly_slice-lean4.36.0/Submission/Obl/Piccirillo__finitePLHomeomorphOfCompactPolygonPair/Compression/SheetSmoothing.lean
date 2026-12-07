-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SheetSmoothing.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SheetWeightPatches

/-! A finite sheet atlas gives a single smooth height near a prescribed
compact set, with uniform control of values and of a transverse derivative. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology LeanEval.KnotTheory MeasureTheory
open scoped ContDiff Convolution

theorem smoothWeight_locally_close {h : R3 → ℝ} (ch : Continuous h) (x : R3)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ b : ContDiffBump (0:R3), b.rOut < r →
      dist (smoothWeight b h y) (h y) < ε := by
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp
    (ch.continuousAt (x := x) (ball_mem_nhds (h x) (by linarith : 0 < ε/3)))
  refine ⟨d/3,by positivity,?_⟩
  intro y hy b small
  have cy : dist (h y) (h x) < ε/3 := near (ball_subset_ball (by linarith) hy)
  have le := b.dist_normed_convolution_le (μ := volume) ch.aestronglyMeasurable (ε := ε/3+ε/3)
    (x₀ := y) (fun z hz => by
      have within : z ∈ ball x d := mem_ball.mpr ((dist_triangle z y x).trans_lt
        (by linarith [mem_ball.mp hy,mem_ball.mp hz]))
      exact (dist_triangle_right (h z) (h y) (h x)).trans (add_le_add (mem_ball.mp (near within)).le cy.le))
  exact le.trans_lt (by linarith)

private theorem uniform_bump_radius {Y : Type*} [TopologicalSpace Y] {K : Set Y} (compact : IsCompact K)
    (P : ContDiffBump (0:R3) → Y → Prop)
    (localBound : ∀ x ∈ K, ∃ r > 0,
      ∀ᶠ y in 𝓝[K] x, ∀ b : ContDiffBump (0:R3), b.rOut < r → P b y) :
    ∃ r > 0, ∀ b : ContDiffBump (0:R3), b.rOut < r → ∀ y ∈ K, P b y := by
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ K, y ∈ K → ∀ b : ContDiffBump (0:R3), b.rOut < t → P b y := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨r,hr,near⟩ := localBound x hx
    filter_upwards [(continuous_fst.tendsto ((0:ℝ),x)).eventually (gt_mem_nhds hr),
      (continuous_snd.tendsto ((0:ℝ),x)).eventually (eventually_nhdsWithin_iff.mp near)] with z hz hn hy b hb
    exact hn hy b (hb.trans hz)
  obtain ⟨r,hr,within⟩ := Metric.mem_nhds_iff.mp all
  have inside : r/2 ∈ ball (0:ℝ) r := by rw [mem_ball_zero_iff,Real.norm_of_nonneg (by positivity)]; linarith
  exact ⟨r/2,half_pos hr,fun b hb y hy => within inside y hy hy b hb⟩

variable {Y : Type*} [TopologicalSpace Y] {q : Y → R3} {w : C(Y,ℝ)}

namespace SheetWeightPatch
variable (A : Finset (SheetWeightPatch q w))

def domain : Set Y := ⋃ P ∈ A, P.inner

theorem domain_open (hq : IsLocalHomeomorph q) : IsOpen (domain A) :=
  isOpen_iUnion fun P => isOpen_iUnion fun _ => P.inner_open hq

theorem finite_atlas {K : Set Y} (hk : IsCompact K) (q : Y → R3) (hq : IsLocalHomeomorph q) (w : C(Y,ℝ)) :
    ∃ A : Finset (SheetWeightPatch q w), K ⊆ domain A := by
  classical
  choose P hp using fun x : Y => exists_at q hq w x
  obtain ⟨F,cover⟩ := hk.elim_finite_subcover (fun x => (P x).inner) (fun x => (P x).inner_open hq)
    (fun x _ => mem_iUnion.mpr ⟨x,by have h := (P x).center_mem; rwa [hp x] at h⟩)
  refine ⟨F.image P,?_⟩
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion₂.mpr ⟨P i,Finset.mem_image_of_mem P hi,mem⟩

theorem common_radius : ∃ r > 0, ∀ P ∈ A, r ≤ P.radius := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | insert P T _ ih =>
    obtain ⟨r,hr,good⟩ := ih
    exact ⟨min P.radius r,lt_min P.positive hr,fun Q hQ =>
      (Finset.mem_insert.mp hQ).elim (fun eq => eq ▸ min_le_left ..) (fun h => (min_le_right ..).trans (good Q h))⟩

def averaged (b : ContDiffBump (0:R3)) (y : Y) : ℝ := by
  classical
  exact if h : ∃ P ∈ A, y ∈ P.inner then smoothWeight b h.choose.formula (q y) else 0

theorem averaged_on [T2Space Y] (hq : IsLocalHomeomorph q) (b : ContDiffBump (0:R3))
    (small : ∀ P ∈ A, b.rOut ≤ P.radius) (P : SheetWeightPatch q w) (mem : P ∈ A) :
    EqOn (averaged A b) (smoothWeight b P.formula ∘ q) P.inner := by
  classical
  intro y hy
  have hit : ∃ Q ∈ A, y ∈ Q.inner := ⟨P,mem,hy⟩
  rw [averaged,dite_eq_left hit]
  exact hit.choose.averages_agree hq P hit.choose_spec.2 hy b (small _ hit.choose_spec.1) (small _ mem)

end SheetWeightPatch

/-- The smooth replacement has a global Euclidean formula locally over
each sheet. The lower derivative estimate uses any prescribed continuous
field on the compact subset on which the original branches share a slope. -/
theorem smooth_weight_on_sheets [T2Space Y] (q : Y → R3) (hq : IsLocalHomeomorph q)
    (w : C(Y,ℝ)) {K D : Set Y} (hk : IsCompact K) (hd : IsCompact D) (sub : D ⊆ K)
    (v : Y → R3) (cv : ContinuousOn v D) {c ε : ℝ} (pos : 0 < ε)
    (branches : ∀ x ∈ D, ∃ (h : R3 → ℝ) (s : ℝ), c < s ∧
      w =ᶠ[𝓝 x] h ∘ q ∧ Nonempty (ScalarBranchesAt h (q x) (v x) s)) :
    ∃ (U : Set Y) (g : Y → ℝ), IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ U, ∃ F : R3 → ℝ, ContDiff ℝ ∞ F ∧ g =ᶠ[𝓝 x] F ∘ q) ∧
      (∀ x ∈ K, dist (g x) (w x) < ε) ∧
      ∀ x ∈ D, ∃ F : R3 → ℝ, ContDiff ℝ ∞ F ∧ g =ᶠ[𝓝 x] F ∘ q ∧
        c ≤ fderiv ℝ F (q x) (v x) := by
  classical
  obtain ⟨A,cover⟩ := SheetWeightPatch.finite_atlas hk q hq w
  obtain ⟨R,hR,small⟩ := SheetWeightPatch.common_radius A
  let g := SheetWeightPatch.averaged A
  have localFormula (b : ContDiffBump (0:R3)) (hb : b.rOut < R)
      (P : SheetWeightPatch q w) (hp : P ∈ A) {y : Y} (hy : y ∈ P.inner) :
      g b =ᶠ[𝓝 y] smoothWeight b P.formula ∘ q :=
    Filter.mem_of_superset ((P.inner_open hq).mem_nhds hy)
      (fun _ h => SheetWeightPatch.averaged_on A hq b (fun Q hQ => hb.le.trans (small Q hQ)) P hp h)
  obtain ⟨a,ha,close⟩ := uniform_bump_radius hk (fun b y => dist (g b y) (w y) < ε) (by
    intro x hx
    obtain ⟨P,hp,px⟩ := mem_iUnion₂.mp (cover hx)
    obtain ⟨r,hr,bound⟩ := smoothWeight_locally_close P.formula.continuous (q x) pos
    refine ⟨min r R,lt_min hr hR,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((P.inner_open hq).mem_nhds px),
      mem_nhdsWithin_of_mem_nhds (hq.continuous.continuousAt (ball_mem_nhds (q x) hr))] with y hy near b hb
    rw [(localFormula b (hb.trans_le (min_le_right ..)) P hp hy).eq_of_nhds,← P.represents_at hy]
    exact bound _ near b (hb.trans_le (min_le_left ..)))
  let Deriv (b : ContDiffBump (0:R3)) (y : Y) := ∃ F : R3 → ℝ, ContDiff ℝ ∞ F ∧
    g b =ᶠ[𝓝 y] F ∘ q ∧ c ≤ fderiv ℝ F (q y) (v y)
  obtain ⟨b₀,hb₀,lower⟩ := uniform_bump_radius hd Deriv (by
    intro x hx
    obtain ⟨P,hp,px⟩ := mem_iUnion₂.mp (cover (sub hx))
    obtain ⟨h,s,lt,rep,⟨B⟩⟩ := branches x hx
    have base : P.formula ∘ q =ᶠ[𝓝 x] w := by
      filter_upwards [((P.inner_open hq).mem_nhds px)] with y hy
      exact P.represents_at hy
    have agree := base.trans rep
    have eq : P.formula =ᶠ[𝓝 (q x)] h := by
      rw [← hq.isOpenMap.map_nhds_eq (hq.continuous.continuousAt (x := x))]; exact agree
    have C : ScalarBranchesAt P.formula (q x) (v x) s :=
      { B with select := by filter_upwards [eq,B.select] with y e ⟨H,mem,sel⟩; exact ⟨H,mem,e.trans sel⟩ }
    obtain ⟨r,hr,estimate⟩ := C.smoothWeight_lower P.formula.continuous lt
    refine ⟨min r R,lt_min hr hR,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((P.inner_open hq).mem_nhds px),
      mem_nhdsWithin_of_mem_nhds (hq.continuous.continuousAt (ball_mem_nhds (q x) hr)),
      (cv x hx) (ball_mem_nhds (v x) hr)] with y hy near field b hb
    exact ⟨_,smoothWeight_smooth b P.formula.continuous,
      localFormula b (hb.trans_le (min_le_right ..)) P hp hy,
      estimate b (hb.trans_le (min_le_left ..)) _ near _ field⟩)
  let r := min (min R a) b₀
  have hr : 0 < r := lt_min (lt_min hR ha) hb₀
  let b : ContDiffBump (0:R3) := ⟨r/4,r/2,by positivity,by linarith⟩
  have br : b.rOut < r := half_lt_self hr
  refine ⟨SheetWeightPatch.domain A,g b,SheetWeightPatch.domain_open A hq,cover,?_,
    close b (br.trans_le ((min_le_left ..).trans (min_le_right ..))),lower b (br.trans_le (min_le_right ..))⟩
  intro x hx
  obtain ⟨P,hp,px⟩ := mem_iUnion₂.mp hx
  exact ⟨_,smoothWeight_smooth b P.formula.continuous,localFormula b
    (br.trans_le ((min_le_left ..).trans (min_le_left ..))) P hp px⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
