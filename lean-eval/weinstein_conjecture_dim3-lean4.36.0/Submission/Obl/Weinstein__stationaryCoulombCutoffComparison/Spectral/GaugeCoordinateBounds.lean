-- Adapted from this LOT tree, o060 at f6e9829, GaugeCoordinateBounds.lean.
-- Adapted from this LOT tree, o058/x0147 at ccc446a, GaugeCoordinateBounds.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.IndexCutoff
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.RelativeCut

/-! Uniform estimates for scalar generators and the constant phase in the
reference Galerkin window. -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.EndpointGrade
open Module Set Filter
open scoped Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : Reference V)

/-- After subtracting the scalar reference kernel, the scalar potential is
controlled in ordinary norm by the reference operator applied to it. -/
theorem scalar_gap_split (S : End ℝ V) (hs : S.IsSymmetric)
    (inv : ∀ v, D.op v = 0 → D.op (S v) = 0)
    (p : V) (one : ∀ v, S v = v → D.op v = 0 → ∃ t : ℝ, v = t • p) :
    ∃ C > (0:ℝ), ∀ f, S f = f → ∃ f₀ : V, ∃ t : ℝ, f = f₀ + t • p ∧
      D.op f₀ = D.op f ∧ ‖f₀‖ ≤ C * ‖D.op f‖ := by
  obtain ⟨w,hw,_,isolated⟩ := isolating_width D.resolution D.symmetric
  let K := band D.op ({0} : Set ℝ)
  let : FiniteDimensional ℝ K := D.resolution.finite_band D.symmetric (R := 0)
    (fun e he => by have : e = 0 := he; rw [this,abs_zero])
  have ker : K = D.op.ker := isolated_band_eq_ker isolated rfl
    (fun e he => by have : e = 0 := he; simpa only [this,abs_zero] using hw.le)
  have mem (v : V) : v ∈ K ↔ D.op v = 0 := by rw [ker]; rfl
  have proj (f : V) : K.starProjection (S f) = S (K.starProjection f) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (mem _).mpr (inv _ ((mem _).mp (K.starProjection_apply_mem f)))
    intro v hv
    rw [← map_sub,hs]
    exact K.starProjection_inner_eq_zero f _ ((mem _).mpr (inv v ((mem v).mp hv)))
  refine ⟨1/w,by positivity,?_⟩
  intro f scalar
  let k := K.starProjection f
  have hk : D.op k = 0 := (mem k).mp (K.starProjection_apply_mem f)
  have sk : S k = k := (proj f).symm.trans (congrArg K.starProjection scalar)
  obtain ⟨t,ht⟩ := one k sk hk
  have lower := D.resolution.band_lower D.symmetric (c := 0)
    (K.sub_starProjection_mem_orthogonal f) hw.le (fun i hi => by
      rw [sub_zero]
      apply le_of_not_gt
      intro small
      have ne : D.resolution.value i ≠ 0 := hi
      have hz := isolated _ ne small.le (D.resolution.vector i) (D.resolution.eigen i)
      have un := D.resolution.norm_vector i
      rw [hz,norm_zero] at un
      exact zero_ne_one un)
  have eqn : D.op (f-k) = D.op f := by rw [map_sub,hk,sub_zero]
  refine ⟨f-k,t,by rw [← ht,sub_add_cancel],eqn,?_⟩
  change w * ‖f-k‖ ≤ ‖D.op (f-k) - (0:ℝ) • (f-k)‖ at lower
  rw [eqn,zero_smul,sub_zero] at lower
  calc
    _ = (1/w)*(w*‖f-k‖) := by rw [← mul_assoc,div_mul_cancel₀ _ hw.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

/-- Every fixed nonzero smooth phase vector has a uniformly nonvanishing
projection into the cofinal reference windows. -/
theorem phase_lower (v : V) (hv : v ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ‖v‖/2 ≤ ‖(space D n).starProjection v‖ := by
  have pos := norm_pos_iff.mpr hv
  obtain ⟨N,hN⟩ := exists_nat_ge (2*‖D.op v‖ / ‖v‖)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have npos : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have mass : 2*‖D.op v‖ ≤ (n:ℝ)*‖v‖ := (div_le_iff₀ pos).mp
    (hN.trans (by exact_mod_cast (le_max_left N 1).trans hn))
  have tail := tail_bound D n v
  have bound : 2 * ‖v-(space D n).starProjection v‖ ≤ ‖v‖ := by
    apply le_of_mul_le_mul_left _ npos
    linarith only [tail,mass]
  linarith only [bound,norm_le_norm_sub_add v ((space D n).starProjection v)]


/-- The coordinate constant depends only on a lower bound for the phase mass
and a bound for the perturbation. The cutoff may depend on the operator. -/
theorem coordinate_bounds_uniform (S : End ℝ V) (p : V) {C M m : ℝ}
    (hC : 0 < C) (hM : 0 ≤ M) (hm : 0 < m)
    (split : ∀ f, S f = f → ∃ f₀ : V, ∃ t : ℝ, f = f₀+t • p ∧
      D.op f₀ = D.op f ∧ ‖f₀‖ ≤ C*‖D.op f‖) :
    ∃ L ≥ (1:ℝ), ∀ A : End ℝ V, (∀ v, ‖A v-D.op v‖ ≤ M*‖v‖) → m ≤ ‖A p‖/2 →
      ∀ᶠ n : ℕ in atTop, ∀ c ∈ space D n, ∀ z ∈ space D n,
      ∀ f : V, S f = f → ⟪c,A p⟫ = 0 →
      let x := (space D n).starProjection (c+z+A f)
      ‖z‖ ≤ ‖x‖ → ‖D.op f‖ ≤ ‖x‖ →
      ‖c+z‖ + ‖x‖ + ‖f‖ + ‖D.op f‖ ≤ L * ‖x‖ := by
  let H := 1 + M*C
  let T := (2+H)/m
  let F := C+T*‖p‖
  have posH : 0 ≤ H := by dsimp [H]; positivity
  have posT : 0 ≤ T := by dsimp [T]; positivity
  have posF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨4+(M+1)*F,by linarith only [mul_nonneg (show 0 ≤ M+1 by linarith) posF],?_⟩
  intro A bounded mass
  have phase : A p ≠ 0 := norm_pos_iff.mp (by linarith only [hm,mass])
  filter_upwards [phase_lower D (A p) phase] with n lower c hc z hz f sf perp
  have hn := mass.trans lower
  let P := (space D n).starProjection
  let x := P (c+z+A f)
  change ‖z‖ ≤ ‖x‖ → ‖D.op f‖ ≤ ‖x‖ → _
  intro zle dle
  obtain ⟨f₀,t,hf,hd,small⟩ := split f sf
  have Ac (v : V) : ‖A v‖ ≤ ‖D.op v‖ + M * ‖v‖ := by
    calc
      _ ≤ ‖A v-D.op v‖ + ‖D.op v‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith only [bounded v]
  have f₀bound := small.trans (mul_le_mul_of_nonneg_left dle hC.le)
  have Af₀ : ‖A f₀‖ ≤ H*‖x‖ := by
    have q := Ac f₀
    rw [hd] at q
    dsimp only [H]
    linarith only [q,dle,mul_le_mul_of_nonneg_left f₀bound hM]
  have dis : ⟪c,P (A p)⟫ = 0 := by
    rw [← (space D n).inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hc,perp]
  have cross : ‖t • P (A p)‖ ≤ ‖c+t • P (A p)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,real_inner_smul_right,dis,mul_zero,mul_zero,add_zero]
    linarith only [sq_nonneg ‖c‖]
  have xp : x = c + z + P (A f) := by
    change P (c+z+A f) = _
    rw [map_add,Submodule.starProjection_eq_self_iff.mpr ((space D n).add_mem hc hz)]
  have combo : c+t • P (A p) = x-z-P (A f₀) := by
    rw [xp,hf,map_add,map_smul,map_add,map_smul]
    abel
  have tP : |t| * ‖P (A p)‖ ≤ (2+H)*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,combo] at cross
    linarith only [cross,norm_sub_le (x-z) (P (A f₀)),norm_sub_le x z,zle,
      (space D n).norm_starProjection_apply_le (A f₀),Af₀]
  have tb : |t| ≤ T*‖x‖ := by
    have hprod := (mul_le_mul_of_nonneg_left hn (abs_nonneg t)).trans tP
    have ht := (le_div_iff₀ hm).mpr hprod
    calc
      _ ≤ (2+H)*‖x‖/m := ht
      _ = T*‖x‖ := by dsimp [T]; ring
  have fb : ‖f‖ ≤ F*‖x‖ := by
    rw [hf]
    have tri := norm_add_le f₀ (t • p)
    rw [norm_smul,Real.norm_eq_abs] at tri
    dsimp only [F]
    linarith only [tri,f₀bound,mul_le_mul_of_nonneg_right tb (norm_nonneg p)]
  have cz : c+z = x - P (A f) := by rw [xp,add_sub_cancel_right]
  have cbound : ‖c+z‖ ≤ ‖x‖ + ‖P (A f)‖ := (congrArg Norm.norm cz).trans_le (norm_sub_le _ _)
  change ‖c+z‖ + ‖x‖ + ‖f‖ + ‖D.op f‖ ≤ (4+(M+1)*F)*‖x‖
  linarith only [cbound,(space D n).norm_starProjection_apply_le (A f),
    Ac f,dle,fb,mul_le_mul_of_nonneg_left fb hM]


/-- Orthogonality to the constant phase controls its scalar coefficient
uniformly after spectral projection. The two component estimates correspond
to the scalar and exact-connection rows of a projected field. -/
theorem coordinate_bounds (A S : End ℝ V) (p : V) (phase : A p ≠ 0)
    {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (bounded : ∀ v, ‖A v-D.op v‖ ≤ M*‖v‖)
    (split : ∀ f, S f = f → ∃ f₀ : V, ∃ t : ℝ, f = f₀+t • p ∧
      D.op f₀ = D.op f ∧ ‖f₀‖ ≤ C*‖D.op f‖) :
    ∃ L ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ c ∈ space D n, ∀ z ∈ space D n,
      ∀ f : V, S f = f → ⟪c,A p⟫ = 0 →
      let x := (space D n).starProjection (c+z+A f)
      ‖z‖ ≤ ‖x‖ → ‖D.op f‖ ≤ ‖x‖ →
      ‖c+z‖ + ‖x‖ + ‖f‖ + ‖D.op f‖ ≤ L * ‖x‖ := by
  obtain ⟨L,hL,all⟩ := coordinate_bounds_uniform D S p hC hM (half_pos (norm_pos_iff.mpr phase)) split
  exact ⟨L,hL,all A bounded le_rfl⟩

/-- Uniform control of the gauge coordinates only needs the perturbation
bound on the scalar input. The connection may be arbitrarily large on spinors. -/
theorem scalar_coordinate_bounds (S : End ℝ V) (p : V) (sp : S p = p)
    (idem : ∀ v, S (S v) = S v) (contract : ∀ v, ‖S v‖ ≤ ‖v‖) {C M m : ℝ}
    (hC : 0 < C) (hM : 0 ≤ M) (hm : 0 < m)
    (split : ∀ f, S f = f → ∃ f₀ : V, ∃ t : ℝ, f = f₀+t • p ∧
      D.op f₀ = D.op f ∧ ‖f₀‖ ≤ C*‖D.op f‖) :
    ∃ L ≥ (1:ℝ), ∀ A : End ℝ V, (∀ v, S v = v → ‖A v-D.op v‖ ≤ M*‖v‖) → m ≤ ‖A p‖/2 →
      ∀ᶠ n : ℕ in atTop, ∀ c ∈ space D n, ∀ z ∈ space D n,
      ∀ f : V, S f = f → ⟪c,A p⟫ = 0 →
      let x := (space D n).starProjection (c+z+A f)
      ‖z‖ ≤ ‖x‖ → ‖D.op f‖ ≤ ‖x‖ →
      ‖c+z‖ + ‖x‖ + ‖f‖ + ‖D.op f‖ ≤ L * ‖x‖ := by
  obtain ⟨L,hL,all⟩ := coordinate_bounds_uniform D S p hC hM hm split
  refine ⟨L,hL,?_⟩
  intro A bounded mass
  let B := D.op + (A-D.op).comp S
  have same (v : V) (sv : S v = v) : B v = A v := by
    change D.op v + (A (S v)-D.op (S v)) = A v
    rw [sv]; abel
  have bound (v : V) : ‖B v-D.op v‖ ≤ M*‖v‖ := by
    change ‖D.op v + (A (S v)-D.op (S v))-D.op v‖ ≤ _
    rw [add_sub_cancel_left]
    exact (bounded _ (idem v)).trans (mul_le_mul_of_nonneg_left (contract v) hM)
  filter_upwards [all B bound (by rwa [same p sp])] with n hn c hc z hz f sf perp
  specialize hn c hc z hz f sf (by rwa [same p sp])
  simpa only [same f sf] using hn

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
