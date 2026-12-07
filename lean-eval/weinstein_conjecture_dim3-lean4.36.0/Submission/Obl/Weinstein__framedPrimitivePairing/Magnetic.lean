import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Lib.GaugePatching
import Submission.Lib.ReebFlow.Contact

namespace Submission.Obl.Weinstein__framedPrimitivePairing

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

private theorem perpendicular_moment (a m : Fin 3 → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∑ j, a j ^ 2 = 1) (hm : ∑ j, m j ^ 2 = (A^2+B^2)^2)
    (ham : ∑ j, a j * m j = A^2-B^2) (j : Fin 3) :
    |m j - a j| ≤ 2*A*B + |A^2-1| + B^2 := by
  let z := A^2-B^2
  have hperp : ∑ k, (m k - z * a k)^2 = (2*A*B)^2 := by
    have heq (k : Fin 3) : (m k - z * a k)^2 =
      m k^2 - (2*z)*(a k*m k) + z^2*(a k^2) := by ring
    simp_rw [heq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hm, ham, ha]
    dsimp [z]
    ring
  have hsingle (v : Fin 3 → ℝ) : v j ^ 2 ≤ ∑ k, v k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)
  have hp : |m j - z*a j| ≤ 2*A*B :=
    abs_le_of_sq_le_sq ((hsingle _).trans_eq hperp) (by positivity)
  have haj : |a j| ≤ 1 :=
    abs_le_of_sq_le_sq (by simpa using (hsingle a).trans_eq ha) zero_le_one
  have hz : |z-1| ≤ |A^2-1| + B^2 := calc
    _ = |(A^2-1)-B^2| := by congr 1; dsimp [z]; ring
    _ ≤ |A^2-1| + |B^2| := abs_sub _ _
    _ = _ := by rw [abs_of_nonneg (sq_nonneg B)]
  calc
    |m j-a j| = |(m j-z*a j)+(z-1)*a j| := by congr 1; ring
    _ ≤ |m j-z*a j| + |(z-1)*a j| := abs_add_le .. 
    _ ≤ 2*A*B + (|A^2-1| + B^2) := by
      rw [abs_mul]
      exact add_le_add hp ((mul_le_mul_of_nonneg_left haj (abs_nonneg _)).trans
        (by simpa using hz))
    _ = _ := by ring

private theorem scalar_bounds {A B L r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 1 ≤ L) (hr : 1 ≤ r) (ha : A ≤ 1 + L/r)
    (hb : B^2 ≤ L/r * max 0 (1-A^2) + L/r^2) :
    r * (2*A*B + |A^2-1| + B^2) ≤ 10*(1+L)^2 * (1+r*max 0 (1-A^2)) ∧
      1+r*max 0 (1-A^2) ≤ 1+(2*L+L^2)+r*(1-A^2) := by
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hLp : 0 ≤ L := zero_le_one.trans hL
  let t := max 0 (1-A^2)
  let W := 1+r*t
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (by linarith only [sq_nonneg A])
  have hw1 : 1 ≤ W := by dsimp [W]; linarith only [mul_nonneg hrp.le ht0]
  have ha1 := ha.trans (add_le_add_right (div_le_self hLp hr) 1)
  have hOver : r*(A^2-1) ≤ 2*L+L^2 := calc
    _ ≤ r*((1+L/r)^2-1) := by
      gcongr
    _ = 2*L+L^2/r := by field_simp; ring
    _ ≤ _ := add_le_add_right (div_le_self (sq_nonneg L) hr) _
  have hClip : r*|A^2-1| ≤ (2*L+L^2)*W + r*t ∧ W ≤ 1+(2*L+L^2)+r*(1-A^2) := by
    have hO : 0 ≤ 2*L+L^2 := by positivity
    have hOW : 2*L+L^2 ≤ (2*L+L^2)*W := le_mul_of_one_le_right hO hw1
    by_cases hx : 1 ≤ A^2
    · simp only [t,W,max_eq_left (sub_nonpos.mpr hx),mul_zero,add_zero,
        abs_of_nonneg (sub_nonneg.mpr hx)] at *
      constructor <;> linarith only [hOver]
    · have h := le_of_not_ge hx
      simp only [t,W,max_eq_right (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)] at *
      constructor <;> linarith only [hO,hOW]
  have hr2 : (r*B)^2 ≤ L*W := calc
    _ = r^2*B^2 := mul_pow .. 
    _ ≤ r^2*(L/r*t + L/r^2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by dsimp [W]; field_simp; ring
  have hb1 : 2*(r*B) ≤ (1+L)*W := by nlinarith only [sq_nonneg (r*B-1),hr2,hw1]
  have hb2 : r*B^2 ≤ L*W := calc
    _ ≤ r*(r*B^2) := le_mul_of_one_le_left (mul_nonneg hrp.le (sq_nonneg _)) hr
    _ = (r*B)^2 := by ring
    _ ≤ L*W := hr2
  have hcross : r*(2*A*B) ≤ (1+L)^2*W := calc
    _ = A*(2*(r*B)) := by ring
    _ ≤ (1+L)*((1+L)*W) := mul_le_mul ha1 hb1 (by positivity) (by positivity)
    _ = _ := by ring
  have hlarge : (1+L)^2+(2*L+L^2)+1+L ≤ 10*(1+L)^2 := by nlinarith [sq_nonneg L]
  constructor
  · calc
      _ ≤ ((1+L)^2+(2*L+L^2)+1+L)*W := by
        dsimp only [W] at *
        linarith only [hcross,hClip.1,hb2]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans hw1)
  · exact hClip.2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

private theorem continuous_frame_curl [CompleteSpace E] (h : OneForm I (M := M)) (j : Fin 3) :
    Continuous (fun x ↦ g.frame.curl (g.frame.components h) x j) := by
  have hcomp (k : Fin 3) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec k)
  have hder (i k : Fin 3) : Continuous (fun x ↦
      g.frame.deriv i (fun y ↦ g.frame.components h y k) x) :=
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply
      (Submission.Lib.GaugePatching.gaugeDifferential (hcomp k)) (g.frame.vec i)).continuous
  have hbr (i l k : Fin 3) : Continuous (g.frame.bracket i l k) := by
    let : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    let : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    let V : SmoothVectorField I (M := M) :=
      ⟨VectorField.mlieBracket I (g.frame.vec i) (g.frame.vec l),
        fun x ↦ ((g.frame.vec i).contMDiff x).mlieBracket_vectorField ((g.frame.vec l).contMDiff x)
          (by simp)⟩
    exact (Submission.Lib.ReebFlow.contMDiff_oneForm_apply (g.frame.covec k) V).continuous
  exact ((hder _ _).sub (hder _ _)).sub (continuous_finsetSum _ fun k _ ↦
    (hbr _ _ k).mul (hcomp k).continuous)

omit [MeasurableSpace M] in
private theorem uniform_component_bound [CompactSpace M] (v : Fin 3 → M → ℝ)
    (hv : ∀ j, Continuous (v j)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x j, |v j x| ≤ C := by
  choose K hK using fun j ↦ isCompact_univ.exists_bound_of_continuousOn (hv j).continuousOn
  obtain ⟨A,hA⟩ := Finite.bddAbove_range K
  exact ⟨max 0 A,le_max_left _ _,fun x j ↦
    ((hK j x (mem_univ x)).trans (hA (mem_range_self j))).trans (le_max_right _ _)⟩

/-- A single nonnegative continuous density controls the supremum of the magnetic
field and its total mass, uniformly over scales and solutions. -/
theorem magnetic_density_bounds [CompleteSpace E] [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol]
    (h : OneForm I (M := M)) (L b : ℝ) (hL : 1 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u →
      Pointwise g L r u → ∃ W : M → ℝ, Continuous W ∧ (∀ x, 1 ≤ W x ∧ W x ≤ 2*r) ∧
      (∀ x j, |g.frame.magnetic u.curvature x j| ≤ K*W x) ∧
      ∫ x, W x ∂g.vol ≤ K*(1+|energy g b u|) := by
  obtain ⟨H,hH,hcurl⟩ := uniform_component_bound _ (continuous_frame_curl g h)
  let D := 10*(1+L)^2
  let V := g.vol.real univ
  let O := 2*L+L^2
  let P := ∫ x, ∑ j, g.frame.components a x j * g.frame.curl (g.frame.components h) x j ∂g.vol
  let J := |V*(1+O)-b+P|+1
  let K := max 1 (max (D+H) J)
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K,hk,?_⟩
  intro r u hr hu hpoint
  let W (x : M) := 1+r*max 0 (1-alpha g u x^2)
  have hr0 := zero_le_one.trans hr
  have hlen := (continuous_spinor_lengths g u hu.1.continuous).1
  have hc : Continuous W := continuous_const.add
    ((continuous_const.max (continuous_const.sub (hlen.pow 2))).const_mul r)
  have hw (x : M) : 1 ≤ W x ∧ W x ≤ 2*r := by
    have ht : max 0 (1-alpha g u x^2) ≤ 1 :=
      max_le zero_le_one (by linarith only [sq_nonneg (alpha g u x)])
    dsimp only [W]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hr0 (le_max_left _ _)),
      by linarith only [hr,mul_le_mul_of_nonneg_left ht hr0]⟩
  have hs (x : M) := scalar_bounds (Real.sqrt_nonneg _ : 0 ≤ alpha g u x)
    (Real.sqrt_nonneg _ : 0 ≤ beta g u x) hL hr (hpoint x).1 (hpoint x).2
  refine ⟨W,hc,hw,fun x j ↦ ?_,?_⟩
  · have hi := spinor_length_identities g u x
    have hp := perpendicular_moment (g.frame.components a x) (fun k ↦ moment k (u.spinor x))
      _ _ (Real.sqrt_nonneg _ : 0 ≤ alpha g u x) (Real.sqrt_nonneg _ : 0 ≤ beta g u x)
      (g.unit x) ((spinor_moment_norm _).trans (congrArg (·^2) hi.1.symm)) hi.2.symm j
    have hbound : r * |moment j (u.spinor x)-g.frame.components a x j| ≤ D*W x :=
      (mul_le_mul_of_nonneg_left hp hr0).trans (hs x).1
    have hK : D+H ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    rw [hu.2.2.2 x j]
    calc
      _ ≤ |r*(moment j (u.spinor x)-g.frame.components a x j)| +
           |g.frame.curl (g.frame.components h) x j| := abs_add_le ..
      _ ≤ D*W x + H*W x := by
        rw [abs_mul, abs_of_nonneg hr0]
        exact add_le_add hbound ((hcurl x j).trans (le_mul_of_one_le_right hH (hw x).1))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hK (zero_le_one.trans (hw x).1)
  · have int (f : M → ℝ) (hf : Continuous f) : Integrable f g.vol :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hd : Continuous (fun x ↦ r*(1-alpha g u x^2)) :=
      (continuous_const.sub (hlen.pow 2)).const_mul r
    have hmono := integral_mono (int _ hc) ((integrable_const (1+O)).add (int _ hd))
      (fun x ↦ (hs x).2)
    simp only [Pi.add_apply] at hmono
    rw [integral_add (integrable_const _) (int _ hd), integral_const, integral_const_mul,
      smul_eq_mul] at hmono
    have hmass := integrated_signed_mass g u h hr0 b hu
    change _ ≤ energy g b u - b + P at hmass
    have hAbs := le_abs_self (V*(1+O)-b+P)
    have hJ : J ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have henv := le_abs_self (energy g b u)
    have heK := le_mul_of_one_le_left (abs_nonneg (energy g b u)) hk
    change (∫ x, W x ∂g.vol) ≤ V*(1+O) + _ at hmono
    dsimp only [J] at hJ
    linarith only [hmono,hmass,hAbs,hJ,henv,heK]

end

end Submission.Obl.Weinstein__framedPrimitivePairing
