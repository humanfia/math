import Submission.Lib.FramedMonopole
import Submission.Lib.ReebFlow.Contact

/-! # Adapting a smooth framing to a contact form

The construction changes basis in the entire tangent space. It applies whether
or not the oriented contact plane is trivial as a bundle.
-/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.AdaptedFrame

open LeanEval.Geometry.WeinsteinConjecture3DProblem Submission.Lib.FramedMonopole
open Submission.Lib.ReebFlow Matrix
open scoped Manifold ContDiff Matrix

private abbrev Triple := Fin 3 → ℝ
private def horiz (u : Triple) (i : Fin 3) : Triple := Pi.single i 1 - u i • u

private theorem cross_horiz {u : Triple} (hu : u ⬝ᵥ u = 1) (i : Fin 3) :
    horiz u (i+1) ⨯₃ horiz u (i+2) = u i • u := by
  have H := hu
  simp only [dotProduct, Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at H
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [horiz, cross_apply, Pi.single_apply, smul_eq_mul] <;>
    first | linear_combination -H | ring

private def normContact (b : Triple) := Real.sqrt (b ⬝ᵥ b)
private def direction (b : Triple) : Triple := (normContact b)⁻¹ • b
private def kernelVector (b m : Triple) : Triple := (b ⬝ᵥ m)⁻¹ • m
private def orient (b m : Triple) := (b ⬝ᵥ m) / |b ⬝ᵥ m|
private def transverseScale (b m : Triple) := Real.sqrt (2 * normContact b / |b ⬝ᵥ m|)

private def vecRow (b m : Triple) (i : Fin 3) : Triple :=
  (orient b m * direction b i) • kernelVector b m + transverseScale b m • horiz (direction b) i

private def covRow (b m : Triple) (i : Fin 3) : Triple :=
  (transverseScale b m)⁻¹ • Pi.single i 1 +
    (orient b m * direction b i - (transverseScale b m)⁻¹ * kernelVector b m i) • b

private theorem normContact_pos {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) : 0 < normContact b := by
  apply Real.sqrt_pos.mpr
  apply Finset.sum_pos'
  · exact fun i _ => mul_self_nonneg (b i)
  · by_contra! h
    apply hd
    have hzero (i : Fin 3) : b i = 0 := by
      nlinarith [h i (Finset.mem_univ i)]
    simp [dotProduct, hzero]

private theorem direction_unit {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) : direction b ⬝ᵥ direction b = 1 := by
  have hN := (normContact_pos hd).ne'
  have hs : normContact b ^ 2 = b ⬝ᵥ b := Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  simp only [direction, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← hs]
  field_simp

private theorem ortho_horiz {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) (j : Fin 3) :
    b ⬝ᵥ horiz (direction b) j = 0 := by
  have hn : normContact b • direction b = b := smul_inv_smul₀ (normContact_pos hd).ne' b
  have hz : direction b ⬝ᵥ horiz (direction b) j = 0 := by simp [horiz, direction_unit hd]
  calc
    _ = (normContact b • direction b) ⬝ᵥ horiz (direction b) j := congrArg (· ⬝ᵥ _) hn.symm
    _ = 0 := by rw [smul_dotProduct, hz, smul_zero]

private theorem eval_vecRow {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) (i : Fin 3) :
    b ⬝ᵥ vecRow b m i = orient b m * direction b i := by
  simp [vecRow, kernelVector, ortho_horiz hd, smul_eq_mul, hd]

private theorem orient_sq {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) : orient b m ^ 2 = 1 := by
  simp [orient, div_pow, sq_abs, hd]

private theorem scale_pos {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) : 0 < transverseScale b m :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (normContact_pos hd)) (abs_pos.mpr hd))

private theorem coeff_dual {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) (i j : Fin 3) :
    covRow b m i ⬝ᵥ vecRow b m j = if i = j then 1 else 0 := by
  rw [covRow, add_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct, eval_vecRow hd]
  simp only [vecRow, Pi.add_apply, Pi.smul_apply, horiz, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  have hk := (scale_pos hd).ne'
  have hs := orient_sq hd
  field_simp
  linear_combination transverseScale b m * direction b i * direction b j * hs

private theorem magnetic_vecRow {b m : Triple} (hd : b ⬝ᵥ m ≠ 0) (i : Fin 3) :
    m ⬝ᵥ vecRow b m (i+1) ⨯₃ vecRow b m (i+2) = 2 * (b ⬝ᵥ vecRow b m i) := by
  have hm (w : Triple) : m ⬝ᵥ kernelVector b m ⨯₃ w = 0 := by
    simp [kernelVector, LinearMap.smul_apply]
  have hm' (w : Triple) : m ⬝ᵥ w ⨯₃ kernelVector b m = 0 := by simp [kernelVector]
  rw [eval_vecRow hd]
  simp only [vecRow, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    dotProduct_add, dotProduct_smul, hm, hm', smul_zero, zero_add, add_zero]
  rw [cross_horiz (direction_unit hd)]
  simp only [dotProduct_smul, smul_eq_mul]
  have hk : transverseScale b m ^ 2 = 2 * normContact b / |b ⬝ᵥ m| :=
    Real.sq_sqrt (le_of_lt (div_pos (mul_pos (by norm_num) (normContact_pos hd)) (abs_pos.mpr hd)))
  have hpair : m ⬝ᵥ direction b = (b ⬝ᵥ m) / normContact b := by
    rw [direction, dotProduct_smul, dotProduct_comm m b, smul_eq_mul, div_eq_inv_mul]
  rw [hpair]
  dsimp only [orient]
  field_simp [(normContact_pos hd).ne', abs_ne_zero.mpr hd] at hk ⊢
  linear_combination direction b i * hk



private theorem volume_identity (b m v w : Triple) :
    (b ⬝ᵥ b) * (m ⬝ᵥ v ⨯₃ w) = (b ⬝ᵥ m) * (b ⬝ᵥ v ⨯₃ w) +
      (b ⬝ᵥ v) * (b ⬝ᵥ w ⨯₃ m) + (b ⬝ᵥ w) * (b ⬝ᵥ m ⨯₃ v) := by
  norm_num [dotProduct, Fin.sum_univ_succ, cross_apply]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def combine (f : Frame I M) (x : M) (b : Triple) : TangentSpace I x :=
  ∑ j, b j • f.vec j x

private def coords (f : Frame I M) (x : M) (v : TangentSpace I x) : Triple :=
  fun i => f.covec i x v

private theorem combine_coords (f : Frame I M) (x : M) (v : TangentSpace I x) :
    combine f x (coords f x v) = v := f.expand x v

private theorem coord_combine (f : Frame I M) (x : M) (b : Triple) (i : Fin 3) :
    f.covec i x (combine f x b) = b i := by
  simp [combine, map_sum, f.dual, smul_eq_mul]

private theorem apply_combine (f : Frame I M) (a : OneForm I (M := M)) (x : M) (b : Triple) :
    a x (combine f x b) = f.components a x ⬝ᵥ b := by
  delta Frame.components
  simp [combine, map_sum, dotProduct, smul_eq_mul, mul_comm]

private theorem apply_coords (f : Frame I M) (a : OneForm I (M := M)) (x : M) (v : TangentSpace I x) :
    a x v = f.components a x ⬝ᵥ coords f x v := by
  exact (congrArg (a x) (combine_coords f x v)).symm.trans (apply_combine ..)

variable [FiniteDimensional ℝ E] [T2Space M]

private theorem magnetic_combine (f : Frame I M) {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (hF : IsExteriorDerivative I a F) (x : M) (b c : Triple) :
    F x (combine f x b) (combine f x c) = f.magnetic F x ⬝ᵥ b ⨯₃ c := by
  let v := fun j => f.vec j x
  have hs (i : Fin 3) := exteriorDerivative_apply_self hF x (v i)
  have ha (i j : Fin 3) := exteriorDerivative_skew hF x (v i) (v j)
  change F x (∑ j, b j • v j) (∑ j, c j • v j) =
    (fun j => F x (v (j+1)) (v (j+2))) ⬝ᵥ b ⨯₃ c
  norm_num [Fin.sum_univ_succ, dotProduct, cross_apply, ha 1 0, ha 2 1, ha 0 2, hs]
  ring

/-- The contact volume density in an arbitrary smooth frame is nowhere zero. -/
theorem contact_volume_ne_zero (f : Frame I M) {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (ha : IsContactForm3 I a F) (x : M) :
    f.components a x ⬝ᵥ f.magnetic F x ≠ 0 := by
  let b := f.components a x
  let m := f.magnetic F x
  obtain ⟨hn, v, w, hv, hw, hvw⟩ := ha.2 x
  have hb : b ≠ 0 := by
    intro he
    apply hn
    apply ContinuousLinearMap.ext
    intro v
    rw [apply_coords f a x]
    change b ⬝ᵥ _ = 0
    simp [he]
  rw [apply_coords f a x] at hv hw
  have hcross : m ⬝ᵥ coords f x v ⨯₃ coords f x w ≠ 0 := by
    rwa [← magnetic_combine f ha.1, combine_coords, combine_coords]
  intro h
  have hd := volume_identity b m (coords f x v) (coords f x w)
  rw [show b ⬝ᵥ m = 0 from h, show b ⬝ᵥ coords f x v = 0 from hv,
    show b ⬝ᵥ coords f x w = 0 from hw] at hd
  simp only [zero_mul, add_zero] at hd
  exact mul_ne_zero (fun H => hb (dotProduct_self_eq_zero.mp H)) hcross hd

variable [Fact (Module.finrank ℝ E = 3)]

/-- In dimension three a smooth frame and coframe with the Kronecker pairings
automatically span the tangent space. -/
def frameOfDual (v : Fin 3 → SmoothVectorField I (M := M)) (p : Fin 3 → OneForm I (M := M))
    (h : ∀ i j x, p i x (v j x) = if i = j then 1 else 0) : Frame I M where
  vec := v
  covec := p
  dual := h
  expand := by
    intro x w
    let L : TangentSpace I x →ₗ[ℝ] Triple := LinearMap.pi fun i => (p i x).toLinearMap
    have hL (b : Triple) : L (∑ j, b j • v j x) = b := by
      funext i
      change (p i x) _ = _
      simp [map_sum, h, smul_eq_mul]
    have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ Triple := by
      change Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℝ)
      simpa using (Fact.out : Module.finrank ℝ E = 3)
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
      (show Function.Surjective L from fun b => ⟨_, hL b⟩)
    exact hL (L w)



omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [Fact (Module.finrank ℝ E = 3)] in
private theorem row_smooth (b m : M → Triple)
    (hb : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x i))
    (hm : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (fun x => m x i))
    (hd : ∀ x, b x ⬝ᵥ m x ≠ 0) (i j : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => vecRow (b x) (m x) i j) ∧
    ContMDiff I 𝓘(ℝ) ∞ (fun x => covRow (b x) (m x) i j) := by
  have hbb : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x ⬝ᵥ b x) :=
    ContMDiff.sum fun j _ => (hb j).mul (hb j)
  have hbm : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x ⬝ᵥ m x) :=
    ContMDiff.sum fun j _ => (hb j).mul (hm j)
  have hbb₀ (x : M) : b x ⬝ᵥ b x ≠ 0 := by
    intro H
    exact hd x (by simp [dotProduct_self_eq_zero.mp H])
  have hN : ContMDiff I 𝓘(ℝ) ∞ (fun x => normContact (b x)) :=
    fun x => (Real.contDiffAt_sqrt (hbb₀ x)).contMDiffAt.comp x (hbb x)
  have habs (r : ℝ) (hr : r ≠ 0) : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => |t|) r :=
    (contDiffAt_abs hr).contMDiffAt
  have ha : ContMDiff I 𝓘(ℝ) ∞ (fun x => |b x ⬝ᵥ m x|) :=
    fun x => (habs _ (hd x)).comp (f := fun y => b y ⬝ᵥ m y) x (hbm x)
  have hNinv := hN.inv₀ (fun x => (normContact_pos (hd x)).ne')
  have hminv := hbm.inv₀ hd
  have hσ : ContMDiff I 𝓘(ℝ) ∞ (fun x => orient (b x) (m x)) :=
    hbm.div₀ ha (fun x => abs_ne_zero.mpr (hd x))
  have hq : ContMDiff I 𝓘(ℝ) ∞ (fun x => 2 * normContact (b x) / |b x ⬝ᵥ m x|) :=
    (contMDiff_const.mul hN).div₀ ha (fun x => abs_ne_zero.mpr (hd x))
  have hk : ContMDiff I 𝓘(ℝ) ∞ (fun x => transverseScale (b x) (m x)) :=
    fun x => (Real.contDiffAt_sqrt (div_ne_zero (mul_ne_zero two_ne_zero (normContact_pos (hd x)).ne')
      (abs_ne_zero.mpr (hd x)))).contMDiffAt.comp x (hq x)
  have hkinv := hk.inv₀ (fun x => (scale_pos (hd x)).ne')
  have hu (k : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => direction (b x) k) := hNinv.mul (hb k)
  have hr (k : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => kernelVector (b x) (m x) k) := hminv.mul (hm k)
  constructor
  · exact (((hσ.mul (hu i)).mul (hr j)).add
      (hk.mul (contMDiff_const.sub ((hu i).mul (hu j)))))
  · exact (hkinv.mul contMDiff_const).add (((hσ.mul (hu i)).sub (hkinv.mul (hr i))).mul (hb j))

omit [FiniteDimensional ℝ E] [T2Space M] [Fact (Module.finrank ℝ E = 3)] in
private theorem curl_eq_magnetic (f : Frame I M) {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (h : IsExteriorDerivative I P F) (x : M) (j : Fin 3) :
    f.curl (f.components P) x j = f.magnetic F x j := by
  let V := VectorField.mlieBracket I (⇑(f.vec (j+1))) (⇑(f.vec (j+2))) x
  have ha := congrArg (P x) (f.expand x V)
  simp only [map_sum, map_smul, smul_eq_mul] at ha
  change _ - _ - _ = F x _ _
  rw [h, ← ha]
  rfl

/-- Every smooth framing of a contact three-manifold can be changed to a framing
in which the contact form is unit and its curl is twice the contact form. -/
theorem exists_adapted_frame (f : Frame I M) {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (ha : IsContactForm3 I a F) :
    ∃ g : Frame I M, (∀ x, ∑ j, (g.components a x j) ^ 2 = 1) ∧
      ∀ x j, g.curl (g.components a) x j = 2 * g.components a x j := by
  let b := f.components a
  let m := f.magnetic F
  have hb (i : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => b x i) := contMDiff_oneForm_apply a (f.vec i)
  have hm (i : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => m x i) :=
    contMDiff_twoForm_apply F (f.vec (i+1)) (f.vec (i+2))
  have hd (x : M) : b x ⬝ᵥ m x ≠ 0 := contact_volume_ne_zero f ha x
  have hs := row_smooth b m hb hm hd
  let v (i : Fin 3) : SmoothVectorField I (M := M) :=
    ⟨fun x => combine f x (vecRow (b x) (m x) i),
      ContMDiff.sum_section fun j _ => (hs i j).1.smul_section (f.vec j).contMDiff⟩
  let p (i : Fin 3) : OneForm I (M := M) :=
    ⟨fun x => ∑ j, covRow (b x) (m x) i j • f.covec j x,
      ContMDiff.sum_section fun j _ => (hs i j).2.smul_section (f.covec j).contMDiff⟩
  have hdual (i j : Fin 3) (x : M) : p i x (v j x) = if i = j then 1 else 0 := by
    change (∑ k, covRow (b x) (m x) i k • f.covec k x) (combine f x (vecRow (b x) (m x) j)) = _
    simp only [sum_apply, smul_apply, smul_eq_mul, coord_combine]
    exact coeff_dual (hd x) i j
  let g := frameOfDual v p hdual
  have he (x : M) (j : Fin 3) : g.components a x j = orient (b x) (m x) * direction (b x) j :=
    (apply_combine f a x _).trans (eval_vecRow (hd x) j)
  refine ⟨g, ?_, ?_⟩
  · intro x
    simp_rw [he, mul_pow, orient_sq (hd x), one_mul]
    simpa only [dotProduct, pow_two] using direction_unit (hd x)
  · intro x i
    rw [curl_eq_magnetic g ha.1]
    change F x (combine f x _) (combine f x _) = 2 * a x (combine f x _)
    rw [magnetic_combine f ha.1, apply_combine f a]
    exact magnetic_vecRow (hd x) i



private theorem volume_of_basis_ne_zero {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (ha : IsContactForm3 I a F) (x : M) (v : Fin 3 → TangentSpace I x) (hv : LinearIndependent ℝ v) :
    (∑ i, a x (v i) * F x (v (i+1)) (v (i+2))) ≠ 0 := by
  have hrank : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I x) := by
    change _ = Module.finrank ℝ E
    simpa using (Fact.out : Module.finrank ℝ E = 3).symm
  let B := basisOfLinearIndependentOfCardEqFinrank hv hrank
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank hv hrank
  let b := fun j => a x (v j)
  let m : Triple := fun j => F x (v (j+1)) (v (j+2))
  have hrepr (u : TangentSpace I x) : ∑ j, B.repr u j • v j = u := by
    simpa only [hB] using B.sum_repr u
  have hvec (u : TangentSpace I x) : a x u = b ⬝ᵥ B.repr u := by
    conv_lhs => rw [← hrepr u]
    simp only [b, dotProduct, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨hn, u, w, hu, hw, hFuw⟩ := ha.2 x
  have hb : b ≠ 0 := fun h => hn (ContinuousLinearMap.ext fun u => (hvec u).trans (by simp [h]))
  have hsk (i j : Fin 3) := exteriorDerivative_skew ha.1 x (v i) (v j)
  have hdiag (i : Fin 3) := exteriorDerivative_apply_self ha.1 x (v i)
  have hbil : F x u w = m ⬝ᵥ ((B.repr u : Triple) ⨯₃ (B.repr w : Triple)) := by
    conv_lhs => rw [← hrepr u, ← hrepr w]
    norm_num [m, dotProduct, Fin.sum_univ_succ, cross_apply, hdiag, hsk 1 0, hsk 0 2, hsk 2 1]
    ring
  rw [hvec] at hu hw
  intro hd
  have h := volume_identity b m (B.repr u) (B.repr w)
  rw [show b ⬝ᵥ m = 0 from hd, hu, hw, ← hbil] at h
  exact mul_ne_zero (fun H => hb (dotProduct_self_eq_zero.mp H)) hFuw (by simpa using h)

private def scalarFieldOneForm (a : OneForm I (M := M)) (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    OneForm I (M := M) := ⟨fun x => h x • a x, hh.smul_section a.contMDiff⟩

/-- Form a smooth dual coframe from three independent vector fields using the
contact orientation. The numerator is contraction of the contact volume with the
opposite pair of vectors, and its denominator is the volume of the given basis. -/
def frameOfIndependent {a : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (ha : IsContactForm3 I a F) (v : Fin 3 → SmoothVectorField I (M := M))
    (hv : ∀ x, LinearIndependent ℝ (fun i => v i x)) : Frame I M := by
  let b (i : Fin 3) (x : M) := a x (v i x)
  let m (i : Fin 3) (x : M) := F x (v (i+1) x) (v (i+2) x)
  let d (x : M) := ∑ i, b i x * m i x
  have hb (i) : ContMDiff I 𝓘(ℝ) ∞ (b i) := contMDiff_oneForm_apply _ _
  have hm (i) : ContMDiff I 𝓘(ℝ) ∞ (m i) := contMDiff_twoForm_apply _ _ _
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := ContMDiff.sum fun j _ => (hb j).mul (hm j)
  have hn (x) : d x ≠ 0 := volume_of_basis_ne_zero ha x _ (hv x)
  let w (i : Fin 3) : OneForm I (M := M) :=
    ⟨fun x => F x (v i x), F.contMDiff.clm_bundle_apply
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (v i).contMDiff⟩
  let p (i : Fin 3) : OneForm I (M := M) :=
    scalarFieldOneForm
      (scalarFieldOneForm a (m i) (hm i) + scalarFieldOneForm (w (i+2)) (b (i+1)) (hb _) -
        scalarFieldOneForm (w (i+1)) (b (i+2)) (hb _)) (fun x => (d x)⁻¹) (hd.inv₀ hn)
  apply frameOfDual v p
  intro i j x
  have hsk (i j : Fin 3) := exteriorDerivative_skew ha.1 x (v i x) (v j x)
  have hdiag (j : Fin 3) := exteriorDerivative_apply_self ha.1 x (v j x)
  change (d x)⁻¹ * (m i x * b j x + b (i+1) x * F x (v (i+2) x) (v j x) -
    b (i+2) x * F x (v (i+1) x) (v j x)) = _
  field_simp [hn x]
  fin_cases i <;> fin_cases j <;>
    norm_num [b, d, m, Fin.sum_univ_succ, hdiag, hsk 1 0, hsk 0 2, hsk 2 1] <;> ring

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.AdaptedFrame
