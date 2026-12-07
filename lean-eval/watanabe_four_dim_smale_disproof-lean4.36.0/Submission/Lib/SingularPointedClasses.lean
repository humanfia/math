-- Adapted from: here:o015
import Mathlib

/-! # Pointed singular simplices as continuous maps of a simplex relative to its boundary -/

open CategoryTheory Opposite SSet Convexity Function
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial unitInterval

namespace Submission.Lib.SingularPointedClasses

noncomputable section

abbrev Simplex (n : ℕ) := StdSimplex ℝ (Fin (n+1))

def sides (n : ℕ) : Set (Simplex n) := {p | ∃ j, p.weights j = 0}

variable {X : TopCat.{0}} {n m : ℕ} (x : X)

abbrev singVertex := TopCat.toSSetObj₀Equiv (X := X) |>.symm x

abbrev singularEval {K : SSet.{0}} (φ : K ⟶ TopCat.toSSet.obj X) (s : K _⦋n⦌) :
    C(Simplex n, X) := X.toSSetObjEquiv _ (φ.app _ s)

private theorem eval_natural {K : SSet.{0}} (φ : K ⟶ TopCat.toSSet.obj X)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (s : K _⦋n⦌) (p : Simplex m) :
    singularEval φ (K.map f.op s) p = singularEval φ s (StdSimplex.map f p) := by
  exact congrArg (fun v ↦ X.toSSetObjEquiv (op ⦋m⦌) v p) (φ.naturality_apply f.op s)

private abbrev topGen (n : ℕ) : (Δ[n] : SSet.{0}) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 _)

abbrev evalPointed (s : (TopCat.toSSet.obj X).PtSimplex n (singVertex x)) : C(Simplex n, X) :=
  singularEval s.map (topGen n)

private theorem evalPointed_boundary (s : (TopCat.toSSet.obj X).PtSimplex n (singVertex x))
    (p : Simplex n) (hp : p ∈ sides n) : evalPointed x s p = x := by
  obtain ⟨j, hj⟩ := hp
  cases n with
  | zero => simp at hj
  | succ n =>
    obtain ⟨u, rfl⟩ : p ∈ Set.range (StdSimplex.map j.succAbove) :=
      (StdSimplex.mem_range_map_iff ..).mpr (by simpa [Fin.range_succAbove] using hj)
    have h := eval_natural s.map (SimplexCategory.δ j) (topGen _) u
    apply h.symm.trans
    have hb : (Δ[n + 1].map (SimplexCategory.δ j).op (topGen _)) ∈ (SSet.boundary _).obj _ :=
      (mem_boundary_iff_notMem_range _).mpr ⟨j, fun he ↦ by
        obtain ⟨z, hz⟩ := he
        exact Fin.succAbove_ne j z hz⟩
    exact congrArg (fun v ↦ X.toSSetObjEquiv _ v u) (s.map_eq_of_mem _ hb)

def pointSingular (f : C(Simplex n, X)) (hf : ∀ p ∈ sides n, f p = x) :
    (TopCat.toSSet.obj X).PtSimplex n (singVertex x) where
  map := SSet.yonedaEquiv.symm ((X.toSSetObjEquiv _).symm f)
  comm := by
    ext ⟨⟨m⟩⟩ : 3
    funext a
    apply (X.toSSetObjEquiv _).injective
    ext p
    change f (StdSimplex.map (stdSimplex.objEquiv a.val) p) = x
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).mp a.property
    apply hf
    exact ⟨j, (StdSimplex.mem_range_map_iff _ _).mp ⟨p, rfl⟩ j hj⟩

def pointedSimplexEquiv :
    (TopCat.toSSet.obj X).PtSimplex n (singVertex x) ≃
      {f : C(Simplex n, X) // ∀ p ∈ sides n, f p = x} where
  toFun s := ⟨evalPointed x s, evalPointed_boundary x s⟩
  invFun f := pointSingular x f.val f.property
  left_inv s := by
    apply RelativeMorphism.ext
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply ..).trans (Equiv.symm_apply_apply ..)
  right_inv f := Subtype.ext (by
    change X.toSSetObjEquiv _ (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)) = _
    simp)

private def prismEval {m : SimplexCategory} (s : (Δ[n] ⊗ Δ[1] : SSet.{0}).obj (op m)) :
    C(StdSimplex ℝ (Fin (m.len+1)), I × Simplex n) where
  toFun p := (StdSimplex.homeomorphI (StdSimplex.map (stdSimplex.objEquiv s.2) p),
    StdSimplex.map (stdSimplex.objEquiv s.1) p)
  continuous_toFun := by fun_prop

private def singularPrism (T : C(I × Simplex n, X)) : (Δ[n] ⊗ Δ[1]) ⟶ TopCat.toSSet.obj X where
  app d := ↾fun s ↦ (X.toSSetObjEquiv d).symm (T.comp (prismEval s))
  naturality d e l := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (X.toSSetObjEquiv e).injective
    ext p
    change T (_, _) = T (_, _)
    congr 1
    apply Prod.ext
    · apply congrArg StdSimplex.homeomorphI
      exact StdSimplex.map_comp p l.unop _
    · exact StdSimplex.map_comp p l.unop _

/-- Evaluation of a relative topological homotopy on product simplices. -/
def singularHomotopyOfRel {a b : (TopCat.toSSet.obj X).PtSimplex n (singVertex x)}
    (T : (evalPointed x a).HomotopyRel (evalPointed x b) (sides n)) : a.Homotopy b where
  h := singularPrism T.toContinuousMap
  h₀ := by
    apply SSet.yonedaEquiv.injective
    apply (X.toSSetObjEquiv _).injective
    ext p
    change T (StdSimplex.homeomorphI (StdSimplex.map (fun _ ↦ (0 : Fin 2)) p),
      StdSimplex.map id p) = evalPointed x a p
    simp
  h₁ := by
    apply SSet.yonedaEquiv.injective
    apply (X.toSSetObjEquiv _).injective
    ext p
    change T (StdSimplex.homeomorphI (StdSimplex.map (fun _ ↦ (1 : Fin 2)) p),
      StdSimplex.map id p) = evalPointed x b p
    simp
  rel := by
    ext ⟨⟨m⟩⟩ : 3
    funext z
    apply (X.toSSetObjEquiv _).injective
    ext p
    let t := StdSimplex.homeomorphI (StdSimplex.map (stdSimplex.objEquiv z.2) p)
    let v := StdSimplex.map (stdSimplex.objEquiv z.1.val) p
    change T (t, v) = x
    have hv : v ∈ sides n := by
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).mp z.1.property
      exact ⟨j, (StdSimplex.mem_range_map_iff _ _).mp ⟨p, rfl⟩ j hj⟩
    exact (T.prop t v hv).trans (evalPointed_boundary x a v hv)

/-- Relative simplicial homotopies take the prescribed value wherever the
first barycentric projection has a zero coordinate. Restrict to the face
spanned by the positive coordinates of the parameter point. -/
private theorem prism_boundary {a b : (TopCat.toSSet.obj X).PtSimplex n (singVertex x)}
    (H : a.Homotopy b) (z : (Δ[n] ⊗ Δ[1] : SSet.{0}) _⦋m⦌) (p : Simplex m)
    (hp : StdSimplex.map (stdSimplex.objEquiv z.1) p ∈ sides n) :
    singularEval H.h z p = x := by
  obtain ⟨j, hj⟩ := hp
  let d := p.weights.support.card - 1
  have hcard : p.weights.support.card = d + 1 := by
    have := Finset.card_pos.mpr p.support_weights_nonempty
    dsimp [d]
    omega
  let e : ⦋d⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk (p.weights.support.orderEmbOfFin hcard).toOrderHom
  obtain ⟨q, hq⟩ : p ∈ Set.range (StdSimplex.map e) := by
    apply (StdSimplex.mem_range_map_iff ..).mpr
    change ∀ v, v ∉ Set.range (p.weights.support.orderEmbOfFin hcard) → _
    simp
  let w := (Δ[n] ⊗ Δ[1] : SSet.{0}).map e.op z
  have hw : w.1 ∈ (SSet.boundary n).obj _ := by
    apply (mem_boundary_iff_notMem_range _).mpr
    refine ⟨j, ?_⟩
    rintro ⟨r, rfl⟩
    have hj' := Finsupp.notMem_support_iff.mpr hj
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg p.nonneg] at hj'
    exact hj' (Finset.mem_image_of_mem _ (p.weights.support.orderEmbOfFin_mem hcard r))
  have hv : singularEval H.h w q = x := by
    let v : ((SSet.boundary n).toSSet ⊗ Δ[1] : SSet.{0}) _⦋d⦌ := (⟨w.1, hw⟩, w.2)
    have h := congr($(H.rel).app (op ⦋d⦌) v)
    exact congrArg (fun t ↦ X.toSSetObjEquiv (op ⦋d⦌) t q) h
  have h := eval_natural H.h e z q
  rw [hq] at h
  exact h.symm.trans hv

private abbrev cut (i : Fin (n+2)) : (Δ[n] ⊗ Δ[1] : SSet.{0}) _⦋n⦌ :=
  (topGen n, stdSimplex.objMk₁ i)

private abbrev slab (i : Fin (n+1)) : (Δ[n] ⊗ Δ[1] : SSet.{0}) _⦋n+1⦌ :=
  (stdSimplex.objEquiv.symm (SimplexCategory.σ i), stdSimplex.objMk₁ i.succ.castSucc)

private theorem slab_lower (i : Fin (n+1)) :
    (Δ[n] ⊗ Δ[1] : SSet.{0}).δ i.castSucc (slab i) = cut i.castSucc := by
  apply Prod.ext
  · change stdSimplex.objEquiv.symm (SimplexCategory.δ i.castSucc ≫ SimplexCategory.σ i) = _
    rw [SimplexCategory.δ_comp_σ_self]
  · change Δ[1].δ i.castSucc (stdSimplex.objMk₁ _) = _
    rw [stdSimplex.δ_objMk₁_of_lt _ _ (by exact_mod_cast i.castSucc_lt_succ)]
    rfl

private theorem slab_upper (i : Fin (n+1)) :
    (Δ[n] ⊗ Δ[1] : SSet.{0}).δ i.succ (slab i) = cut i.succ := by
  apply Prod.ext
  · change stdSimplex.objEquiv.symm (SimplexCategory.δ i.succ ≫ SimplexCategory.σ i) = _
    rw [SimplexCategory.δ_comp_σ_succ]
  · change Δ[1].δ i.succ (stdSimplex.objMk₁ _) = _
    rw [stdSimplex.δ_objMk₁_of_le _ _ (by rfl)]
    rfl

private def splitWeight (i : Fin (n+1)) (t : I) (p : Simplex n) : Simplex (n+1) :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _)
    (by simp) (StdSimplex.map (SimplexCategory.δ i.castSucc) p)
      (StdSimplex.map (SimplexCategory.δ i.succ) p)

private lemma splitWeight_zero (i : Fin (n+1)) (p : Simplex n) :
    splitWeight i 0 p = StdSimplex.map (SimplexCategory.δ i.castSucc) p := by
  apply StdSimplex.ext
  simp [splitWeight]

private lemma splitWeight_one (i : Fin (n+1)) (p : Simplex n) :
    splitWeight i 1 p = StdSimplex.map (SimplexCategory.δ i.succ) p := by
  apply StdSimplex.ext
  simp [splitWeight]

private lemma continuous_splitWeight (i : Fin (n+1)) :
    Continuous (fun z : I × Simplex n ↦ splitWeight i z.1 z.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  apply continuous_pi
  intro j
  simp only [Function.comp_apply, splitWeight, StdSimplex.weights_convexCombPair,
    Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  fun_prop

private lemma merge_splitWeight (i : Fin (n+1)) (t : I) (p : Simplex n) :
    StdSimplex.map (SimplexCategory.σ i) (splitWeight i t p) = p := by
  have aux (f : ⦋n⦌ ⟶ ⦋n+1⦌) (h : f ≫ SimplexCategory.σ i = 𝟙 _) :
      StdSimplex.map (SimplexCategory.σ i) (StdSimplex.map f p) = p := by
    rw [← StdSimplex.map_comp]
    change StdSimplex.map (f ≫ SimplexCategory.σ i) p = _
    rw [h]
    exact StdSimplex.map_id p
  rw [splitWeight, (StdSimplex.isAffineMap_map ℝ _).map_convexCombPair,
    aux _ SimplexCategory.δ_comp_σ_self, aux _ SimplexCategory.δ_comp_σ_succ]
  apply StdSimplex.ext
  simp

private def slabHomotopy {a b : (TopCat.toSSet.obj X).PtSimplex n (singVertex x)}
    (H : a.Homotopy b) (i : Fin (n+1)) :
    (singularEval H.h (cut i.castSucc)).HomotopyRel (singularEval H.h (cut i.succ)) (sides n) where
  toFun z := singularEval H.h (slab i) (splitWeight i z.1 z.2)
  continuous_toFun := (singularEval H.h (slab i)).continuous.comp (continuous_splitWeight i)
  map_zero_left p := by
    rw [splitWeight_zero, ← slab_lower i]
    exact (eval_natural H.h _ _ p).symm
  map_one_left p := by
    rw [splitWeight_one, ← slab_upper i]
    exact (eval_natural H.h _ _ p).symm
  prop' t p hp := by
    apply (prism_boundary x H (slab i) _ ?_).trans (prism_boundary x H (cut i.castSucc) p ?_).symm
    · change StdSimplex.map (SimplexCategory.σ i) (splitWeight i t p) ∈ sides n
      rwa [merge_splitWeight]
    · simpa only [show StdSimplex.map (stdSimplex.objEquiv (cut i.castSucc).1) p =
          p from StdSimplex.map_id p] using hp

/-- Moving the vertices of the domain simplex through a simplicial homotopy
one at a time gives a continuous homotopy relative to its boundary. -/
theorem homotopicRel_of_singularHomotopy {a b : (TopCat.toSSet.obj X).PtSimplex n (singVertex x)}
    (H : a.Homotopy b) : (evalPointed x a).HomotopicRel (evalPointed x b) (sides n) := by
  have h (j : Fin (n+2)) :
      (singularEval H.h (cut (0 : Fin (n+2)))).HomotopicRel (singularEval H.h (cut j)) (sides n) :=
    Fin.induction (.refl _) (fun i ih ↦ ih.trans ⟨slabHomotopy x H i⟩) j
  have h₀ : cut (0 : Fin (n+2)) = (ι₁.app _ (topGen n)) := by
    apply Prod.ext
    · rfl
    apply SSet.stdSimplex.ext
    intro j
    simp [stdSimplex.objMk₁_apply, SSet.ι₁_app_snd_apply]
  have h₁ : cut (Fin.last (n+1)) = (ι₀.app _ (topGen n)) := by
    apply Prod.ext
    · rfl
    apply SSet.stdSimplex.ext
    intro j
    simp [stdSimplex.objMk₁_apply, SSet.ι₀_app_snd_apply]
  have hlast := (h (Fin.last (n+1))).symm
  rw [h₀, h₁] at hlast
  change (singularEval (ι₀ ≫ H.h) (topGen n)).HomotopicRel
    (singularEval (ι₁ ≫ H.h) (topGen n)) (sides n) at hlast
  rwa [H.h₀, H.h₁] at hlast

private def precompRel {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {S : Set A} {T : Set B} {f g : C(B, C)}
    (H : f.HomotopyRel g T) (e : C(A, B)) (he : Set.MapsTo e S T) :
    (f.comp e).HomotopyRel (g.comp e) S where
  toHomotopy := H.toHomotopy.comp (.refl e)
  prop' t a ha := H.prop t (e a) (he ha)

variable (e : Simplex n ≃ₜ (Fin n → I)) (he : ∀ p, e p ∈ Cube.boundary (Fin n) ↔ p ∈ sides n)

private def cubeRepresentatives :
    {f : C(Simplex n, X) // ∀ p ∈ sides n, f p = x} ≃ GenLoop (Fin n) X x where
  toFun f := ⟨f.val.comp e.symm, fun u hu ↦ f.property _ ((he _).mp (by simpa using hu))⟩
  invFun g := ⟨g.val.comp e, fun p hp ↦ g.property _ ((he _).mpr hp)⟩
  left_inv f := Subtype.ext (by ext p; simp)
  right_inv g := GenLoop.ext _ _ (by intro u; simp)

/-- The quotient by pointed simplicial homotopies in the singular set agrees
with cubical homotopy groups, using any homeomorphism of the parameter pairs. -/
def classesEquivPiOfHomeomorph :
    RelativeMorphism.HomotopyClass (SSet.boundary n) (Subcomplex.ofSimplex (singVertex x))
      (SSet.const ⟨_, Subcomplex.mem_ofSimplex_obj _⟩) ≃ HomotopyGroup.Pi n X x :=
  Quot.congr ((pointedSimplexEquiv x).trans (cubeRepresentatives x e he)) fun a b ↦ by
    constructor
    · rintro ⟨H⟩
      obtain ⟨T⟩ := homotopicRel_of_singularHomotopy x H
      exact ⟨precompRel (S := Cube.boundary (Fin n)) T (e.symm : C(Fin n → I, Simplex n))
        fun u hu ↦ (he (e.symm u)).mp (by simpa using hu)⟩
    · rintro ⟨T⟩
      let H := precompRel T (e : C(Simplex n, Fin n → I)) (fun p hp ↦ (he p).mpr hp)
      apply Nonempty.intro
      apply singularHomotopyOfRel x
      apply H.cast
      · ext p
        exact congrArg (evalPointed x a) (e.symm_apply_apply p)
      · ext p
        exact congrArg (evalPointed x b) (e.symm_apply_apply p)

end
end Submission.Lib.SingularPointedClasses
