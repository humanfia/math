-- Adapted from this LOT tree, o058/x0145 at 4e175cb, LocalFamilies.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalLinear

/-! # Common time moduli and graph bounds on bounded time intervals -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Real Filter Function
open scoped Topology

variable {ι Z Z' : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup Z']
variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

def LocalBounds (u : ι → ℝ → Z) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ A ≥ (0:ℝ), ∀ i t, |t| ≤ r → ‖u i t‖ ≤ A

def LocalQuarters (u : ι → ℝ → Z) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ A ≥ (0:ℝ), ∀ i, QuarterOn (u i) (Icc (-r) r) A

theorem bounds_of_continuous {u : ℝ → Z} (cu : Continuous u) :
    LocalBounds (fun (_ : ι) => u) := by
  intro r _
  obtain ⟨a,ha⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn cu.continuousOn
  exact ⟨max a 0,le_max_right ..,fun _ t ht => (ha t (abs_le.mp ht)).trans (le_max_left ..)⟩

theorem LocalQuarters.bounds {u : ι → ℝ → Z} (hu : LocalQuarters u) : LocalBounds u := by
  intro r hr
  obtain ⟨a,ha,h⟩ := hu r hr
  exact ⟨a,ha,fun i t ht => (h i).size t (abs_le.mp ht)⟩

theorem LocalQuarters.of_global {u : ι → ℝ → Z} {a : ℝ} (ha : 0 ≤ a) (q : ∀ i, QuarterBound (u i) a) :
    LocalQuarters u := fun _ _ => ⟨a,ha,fun i => ⟨ha,fun t _ => (q i).size t,fun t _ s _ => (q i).incr t s⟩⟩

theorem LocalQuarters.apply {u : ι → ℝ → X} {K : ι → ℝ → X →L[ℝ] Y}
    (hK : LocalQuarters K) (hu : LocalQuarters u) : LocalQuarters (fun i t => K i t (u i t)) := by
  intro r hr
  obtain ⟨a,ha,h⟩ := hK r hr
  obtain ⟨b,hb,h'⟩ := hu r hr
  exact ⟨_,by positivity,fun i => (h i).apply (h' i)⟩

theorem LocalQuarters.add {u v : ι → ℝ → Z} (hu : LocalQuarters u) (hv : LocalQuarters v) :
    LocalQuarters (fun i t => u i t+v i t) := by
  intro r hr
  obtain ⟨a,ha,h⟩ := hu r hr
  obtain ⟨b,hb,h'⟩ := hv r hr
  exact ⟨_,add_nonneg ha hb,fun i => (h i).add (h' i)⟩

theorem LocalBounds.apply {u : ι → ℝ → X} {K : ι → ℝ → X →L[ℝ] Y}
    (hK : LocalBounds K) (hu : LocalBounds u) : LocalBounds (fun i t => K i t (u i t)) := by
  intro r hr
  obtain ⟨a,ha,h⟩ := hK r hr
  obtain ⟨b,hb,h'⟩ := hu r hr
  exact ⟨_,mul_nonneg ha hb,fun i t ht => ((K i t).le_opNorm _).trans
    (mul_le_mul (h i t ht) (h' i t ht) (norm_nonneg _) ha)⟩

theorem LocalBounds.add {u v : ι → ℝ → Z} (hu : LocalBounds u) (hv : LocalBounds v) :
    LocalBounds (fun i t => u i t+v i t) := by
  intro r hr
  obtain ⟨a,ha,h⟩ := hu r hr
  obtain ⟨b,hb,h'⟩ := hv r hr
  exact ⟨_,add_nonneg ha hb,fun i t ht => (norm_add_le _ _).trans (add_le_add (h i t ht) (h' i t ht))⟩

theorem LocalBounds.map {u : ι → ℝ → X} (hu : LocalBounds u) (L : X →L[ℝ] Y) :
    LocalBounds (fun i t => L (u i t)) := by
  intro r hr
  obtain ⟨a,ha,h⟩ := hu r hr
  exact ⟨_,mul_nonneg (norm_nonneg _) ha,fun i t ht => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h i t ht) (norm_nonneg _))⟩

theorem QuarterOn.translate {u : ℝ → Z} {a r v d : ℝ} (q : QuarterOn u (Icc (-(r+d)) (r+d)) a) (hv : |v| ≤ d) :
    QuarterOn (fun t => u (t+v)) (Icc (-r) r) a := by
  have sub (t : ℝ) (ht : t ∈ Icc (-r) r) : t+v ∈ Icc (-(r+d)) (r+d) :=
    abs_le.mp ((abs_add_le t v).trans (add_le_add (abs_le.mpr ht) hv))
  refine ⟨q.nonneg,fun t ht => q.size _ (sub t ht),fun t ht s hs hts => ?_⟩
  simpa only [add_sub_add_right_eq_sub] using q.incr _ (sub t ht) _ (sub s hs)
    (by simpa only [add_sub_add_right_eq_sub] using hts)

theorem local_coefficients (B : W →L[ℝ] W →L[ℝ] Y) {w : ℝ → W} {h : ι → ℝ}
    (hh : ∀ i, |h i| ≤ 1) (qw : LocalQuarters (fun (_ : ι) => w)) :
    LocalQuarters (fun i => translatedCoefficient B w (h i)) := by
  intro r hr
  obtain ⟨a,ha,q⟩ := qw (r+1) (by linarith)
  refine ⟨‖B.flip‖*a+‖B‖*a,by positivity,fun i => ?_⟩
  have sub : Icc (-r) r ⊆ Icc (-(r+1)) (r+1) := Icc_subset_Icc (by linarith) (by linarith)
  exact (((q i).translate (hh i)).map B.flip).add (((q i).mono sub le_rfl).map B)

theorem local_low (J T : X →L[ℝ] Y) (L : X →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ι → ℝ → X} {f : ι → ℝ → Y}
    (bx : LocalBounds x) (bf : LocalBounds f) (flow : ∀ i, Solves J T (x i) (f i)) :
    LocalQuarters (fun i t => L (x i t)) := by
  obtain ⟨A,hA,low⟩ := low_quarter_on J T L hC interp (m := 1) zero_le_one
  intro r hr
  obtain ⟨R,hR,xr⟩ := bx r hr
  obtain ⟨M,hM,fm⟩ := bf r hr
  have hmax : 0 ≤ max R M := le_max_of_le_left hR
  refine ⟨A*max R M,mul_nonneg hA hmax,fun i => low _ (convex_Icc ..) _ _ hmax
    (fun t ht => (xr i t (abs_le.mpr ht)).trans (le_max_left ..)) (fun t ht => ?_) (flow i)⟩
  simpa only [one_mul] using (fm i t (abs_le.mpr ht)).trans (le_max_right R M)

theorem Solves.translate {J T : X →L[ℝ] Y} {x : ℝ → X} {f : ℝ → Y} (flow : Solves J T x f) (a : ℝ) :
    Solves J T (fun t => x (t+a)) (fun t => f (t+a)) := fun t => by
  simpa only [Function.comp_def,id_eq,one_smul] using (flow (t+a)).scomp t ((hasDerivAt_id t).add_const a)

theorem LocalCylinder.linear_family {J T : X →L[ℝ] Y} (op : LocalCylinder J T) (L : X →L[ℝ] W)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3)
    {x : ι → ℝ → X} {K : ι → ℝ → W →L[ℝ] Y} {g : ι → ℝ → Y} (cx : ∀ i, Continuous (x i))
    (cK : ∀ i, Continuous (K i)) (cg : ∀ i, Continuous (g i)) (bu : LocalBounds (fun i t => J (x i t)))
    (qK : LocalQuarters K) (qg : LocalQuarters g) (flow : ∀ i, Solves J T (x i) (fun t => K i t (L (x i t))+g i t)) :
    LocalBounds x := by
  intro r hr
  have h1 : 0 ≤ 1+r := by linarith
  obtain ⟨k,hk,coeff⟩ := qK (1+r) h1
  obtain ⟨G,hG,source⟩ := qg (1+r) h1
  obtain ⟨U,hU,val⟩ := bu (1+r) h1
  obtain ⟨N,get⟩ := op.linear_center L hC hk hG hU interp
  refine ⟨max N 0,le_max_right ..,fun i t ht => ?_⟩
  have shift : Continuous (fun s : ℝ => s+t) := continuous_id.add continuous_const
  have est := get (fun s => x i (s+t)) (fun s => K i (s+t)) (fun s => g i (s+t))
    ((cx i).comp shift) ((cK i).comp shift) ((cg i).comp shift)
    (fun s hs => val i _ ((abs_add_le s t).trans (add_le_add hs ht)))
    ((coeff i).translate ht) ((source i).translate ht) ((flow i).translate t)
  exact (zero_add t ▸ est).trans (le_max_left ..)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
