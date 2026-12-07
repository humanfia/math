import Submission.Lib.ModTwoSingularChains
import Submission.Lib.SmallSingularCochain

/-! Evaluation of cover-small cocycles on second singular homology. -/

noncomputable section

namespace Submission.Obl.Weinstein__goodCoverModTwoPairing

open Submission.Lib Submission.Lib.ModTwoCech Submission.Lib.ModTwoSingularChains

variable {X : Type*} [TopologicalSpace X]

/-- Express a singular simplex using the bundled standard simplex. -/
def bundled {n : ℕ} (σ : SingularSimplex X n) : SmallSingularCochain.Simplex X n :=
  σ.comp (toSimplex n)

def unbundled {n : ℕ} (σ : SmallSingularCochain.Simplex X n) : SingularSimplex X n :=
  σ.comp (ofSimplex n)

theorem bundled_unbundled {n : ℕ} (σ : SmallSingularCochain.Simplex X n) :
    bundled (unbundled σ) = σ := by
  ext t
  exact congrArg σ (ofSimplex_toSimplex n t)

theorem unbundled_bundled {n : ℕ} (σ : SingularSimplex X n) : unbundled (bundled σ) = σ := by
  ext t
  exact congrArg σ (toSimplex_ofSimplex n t)

theorem bundled_face {n : ℕ} (σ : SingularSimplex X (n+1)) (i : Fin (n+2)) :
    bundled (σ.comp (simplexFace n i)) = SmallSingularCochain.reindex (bundled σ) i.succAbove := by
  ext t
  change σ (simplexFace n i (toSimplex n t)) = σ (toSimplex (n+1) (Convexity.StdSimplex.map i.succAbove t))
  rw [toSimplex_map, simplexFace_apply]

def evaluate {n : ℕ} (a : SmallSingularCochain.Simplex X n → F) : Chains X n →ₗ[F] F :=
  chainLift X n (fun σ => a (bundled σ))

theorem evaluate_single {n : ℕ} (a : SmallSingularCochain.Simplex X n → F) (σ : SingularSimplex X n) :
    evaluate a (simplexChain X n σ) = a (bundled σ) := chainLift_simplex ..

theorem evaluate_boundary_two (a : SmallSingularCochain.Simplex X 1 → F) (σ : SingularSimplex X 2) :
    evaluate a (bd X 1 (simplexChain X 2 σ)) = SmallSingularCochain.d₁ a (bundled σ) := by
  have faces (i : Fin 3) : i.succAbove = (![![1,2],![0,2],![0,1]] : Fin 3 → Fin 2 → Fin 3) i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [boundary_simplex, map_sum, evaluate_single, bundled_face, faces,
    show (-1 : F) = 1 by decide, one_pow, one_smul]
  exact Fin.sum_univ_three (fun i : Fin 3 => a (SmallSingularCochain.reindex (bundled σ)
    ((![![1,2],![0,2],![0,1]] : Fin 3 → Fin 2 → Fin 3) i)))

theorem evaluate_boundary_three (a : SmallSingularCochain.Simplex X 2 → F) (σ : SingularSimplex X 3) :
    evaluate a (bd X 2 (simplexChain X 3 σ)) = SmallSingularCochain.d₂ a (bundled σ) := by
  have faces (i : Fin 4) : i.succAbove =
      (![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [boundary_simplex, map_sum, evaluate_single, bundled_face, faces,
    show (-1 : F) = 1 by decide, one_pow, one_smul]
  exact Fin.sum_univ_four (fun i : Fin 4 => a (SmallSingularCochain.reindex (bundled σ)
    ((![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] : Fin 4 → Fin 3 → Fin 4) i)))

theorem eq_on_small {n : ℕ} (V : Cover X) (a b : Chains X n →ₗ[F] F)
    (h : ∀ σ : SingularSimplex X n, Small V σ → a (simplexChain X n σ) = b (simplexChain X n σ))
    {c : Chains X n} (hc : c ∈ smallChains V n) : a c = b c := by
  apply sub_eq_zero.mp
  exact on_smallChains (P := (a - b).ker) (fun σ hσ => sub_eq_zero.mpr (h σ hσ)) hc

/-- Extend a functional through a linear map whose kernel it kills. -/
theorem factor_functional {A B : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (g : A →ₗ[F] B) (a : A →ₗ[F] F) (h : ∀ x, g x = 0 → a x = 0) :
    ∃ l : B →ₗ[F] F, ∀ x, l (g x) = a x := by
  have hk : g.ker ≤ a.ker := fun x hx => LinearMap.mem_ker.mpr (h x (LinearMap.mem_ker.mp hx))
  let a' : g.range →ₗ[F] F :=
    (g.ker.liftQ a hk).comp g.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l, hl⟩ := a'.exists_extend
  refine ⟨l, fun x => ?_⟩
  have hx := LinearMap.congr_fun hl ⟨g x, x, rfl⟩
  change l (g x) = a' ⟨g x, _⟩ at hx
  exact hx.trans (congrArg (g.ker.liftQ a hk)
    (g.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩))

/-- A cochain closed on the small complex descends to singular homology. -/
theorem pairing_of_closed (V : Cover X) (a : Chains X 2 →ₗ[F] F)
    (ha : ∀ b ∈ smallChains V 3, a (bd X 2 b) = 0) :
    ∃ L : H2 X →ₗ[F] F, ∀ z : Cycles X, z.val ∈ smallChains V 2 → L (cycleClass X z) = a z.val := by
  let P := smallChains V 2 ⊓ Cycles X
  let i : P →ₗ[F] Cycles X := Submodule.inclusion inf_le_right
  have hk (c : P) (hc : cycleClass X (i c) = 0) : a c.val = 0 := by
    obtain ⟨b, hb⟩ := (cycleClass_zero X (i c)).mp hc
    obtain ⟨d, hd, he⟩ := exists_small_filling V 1 (z := c.val) c.property.2 c.property.1 hb
    rw [← he]
    exact ha d hd
  obtain ⟨L, hL⟩ := factor_functional (A := P) (B := H2 X) ((cycleClass X).comp i) (a.comp P.subtype) (by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    exact hk)
  exact ⟨L, fun z hz => hL ⟨z.val, hz, z.property⟩⟩

theorem primitive_of_pairing_zero (V : Cover X) (a : Chains X 2 →ₗ[F] F)
    (hz : ∀ z : Cycles X, z.val ∈ smallChains V 2 → a z.val = 0) :
    ∃ p : Chains X 1 →ₗ[F] F, ∀ c ∈ smallChains V 2, p (bd X 1 c) = a c := by
  let P := smallChains V 2
  have hk (c : P) (hc : bd X 1 c.val = 0) : a c.val = 0 := hz ⟨c.val, hc⟩ c.property
  obtain ⟨p, hp⟩ := factor_functional (A := P) (B := Chains X 1) ((bd X 1).comp P.subtype) (a.comp P.subtype) (by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    exact hk)
  exact ⟨p, fun c hc => hp ⟨c, hc⟩⟩

theorem cech_exact_of_primitive (V : Cover X) (w : V.TwoCochain) (hw : V.IsTwoCocycle w)
    (hg : V.IsGood) (p : Chains X 1 →ₗ[F] F)
    (hp : ∀ c ∈ smallChains V 2, p (bd X 1 c) = evaluate (SmallSingularCochain.singular V w) c) :
    V.IsCoboundary w := by
  let b (σ : SmallSingularCochain.Simplex X 1) := p (simplexChain X 1 (unbundled σ))
  have he : evaluate b = p := by
    apply chainMap_ext X 1
    intro σ
    rw [evaluate_single]
    simp only [b, unbundled_bundled]
  apply SmallSingularCochain.coboundary_of_singular_exact V w hw hg b
  intro σ i hi
  let τ := unbundled σ
  have hs : Small V τ := ⟨i, fun t => hi (ofSimplex 2 t)⟩
  have h := hp (simplexChain X 2 τ) (simplexChain_mem_small V 2 hs)
  rw [← he, evaluate_boundary_two, evaluate_single] at h
  simpa only [τ, bundled_unbundled] using h.symm

theorem closed_on_small (V : Cover X) (w : V.TwoCochain) (hw : V.IsTwoCocycle w) :
    ∀ b ∈ smallChains V 3, evaluate (SmallSingularCochain.singular V w) (bd X 2 b) = 0 := by
  intro b hb
  refine eq_on_small V ((evaluate _).comp (bd X 2)) 0 ?_ hb
  rintro σ ⟨i, hi⟩
  change evaluate _ (bd X 2 (simplexChain X 3 σ)) = 0
  rw [evaluate_boundary_three]
  exact SmallSingularCochain.singular_cocycle V w hw _ (i := i) (fun t => hi (toSimplex 3 t))

theorem class_subdivision (k : ℕ) (c : Cycles X) :
    cycleClass X c = cycleClass X ⟨subdivision X k 2 c.val, subdivision_cycle k 1 c.property⟩ := by
  apply sub_eq_zero.mp
  rw [← map_sub, cycleClass_zero]
  exact ⟨_, homotopy_on_cycle k 1 c.property⟩

/-- Evaluate on a common subdivision fine enough for both the ambient cover and the
refinement on which the pullback is exact. -/
theorem pairing_inclusion (V : Cover X) (w : V.TwoCochain) (hw : V.IsTwoCocycle w)
    (L : H2 X →ₗ[F] F)
    (hL : ∀ z : Cycles X, z.val ∈ smallChains V 2 →
      L (cycleClass X z) = evaluate (SmallSingularCochain.singular V w) z.val)
    (s : Set X) (hex : V.ExactOver w (Subtype.val : s → X)) (y : H2 s) : L (inclusion s y) = 0 := by
  let f : C(s,X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨W, b, hb⟩ := SmallSingularCochain.singular_exact_on_refinement V w hw f hex
  let a := evaluate (SmallSingularCochain.singular V w)
  have hp (c : Chains s 2) (hc : c ∈ smallChains W 2) : a (inducedChain f 2 c) = evaluate b (bd s 1 c) := by
    apply eq_on_small W (a.comp (inducedChain f 2)) ((evaluate b).comp (bd s 1)) _ hc
    rintro σ ⟨i, hi⟩
    change evaluate (SmallSingularCochain.singular V w) (inducedChain f 2 (simplexChain s 2 σ)) =
      evaluate b (bd s 1 (simplexChain s 2 σ))
    rw [inducedChain_simplex, evaluate_single, evaluate_boundary_two]
    exact hb (bundled σ) i (fun t => hi (toSimplex 2 t))
  obtain ⟨c, rfl⟩ := cycleClass_surjective s y
  obtain ⟨k, hs, hx⟩ := ((eventually_chain_small W 2 c.val).and
    (eventually_chain_small V 2 (inducedChain f 2 c.val))).exists
  let z : Cycles s := ⟨subdivision s k 2 c.val, subdivision_cycle k 1 c.property⟩
  have hz : (mapCycle f z).val ∈ smallChains V 2 := by
    change inducedChain f 2 (subdivision s k 2 c.val) ∈ smallChains V 2
    rwa [inducedChain_subdivision]
  change L ((homologyFunctor.map (TopCat.ofHom f)) (cycleClass s c)) = 0
  rw [show cycleClass s c = cycleClass s z from class_subdivision k c, cycleClass_map, hL _ hz]
  change a (inducedChain f 2 z.val) = 0
  rw [hp _ hs, show bd s 1 z.val = 0 from z.property, map_zero]

end Submission.Obl.Weinstein__goodCoverModTwoPairing
