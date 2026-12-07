import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.Tactic

/-!
# Geometric realization of simplicial sets: simplex maps and normal forms

For a simplicial set `X`, an `n`-simplex `x` gives a continuous map
`simplexMap X x : Δt n → |X|` from the topological `n`-simplex.

* `exists_desc`, `hom_ext`: the realization is the colimit of its simplices (descent of
  compatible families of continuous maps, from the adjunction `sSetTopAdj`).
* `exists_simplexMap_eq`, `continuous_iff`, `isClosed_iff`: every point lies on a simplex, and
  the realization carries the final topology of the simplex maps.
* `nf`: the normal form of a point, a non-degenerate simplex and an interior point of it
  (Eilenberg–Zilber lemma and the support of a point), with `nf_spec`,
  `nf_simplexMap_of_nonDegenerate`, `nf_simplexMap_fst_le`, `nf_simplexMap_fst_lt`,
  `eq_of_simplexMap_eq`.
-/

open CategoryTheory Simplicial Convexity Topology Opposite

namespace Submission.Obl.hs304_sset_realization_cw.NormalForms
noncomputable section

abbrev Δt (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

theorem t2Space_Δt (n : ℕ) : T2Space (Δt n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space

/-- `StdSimplex.map` along a morphism of the simplex category, as a continuous map. -/
def Δmap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : C(Δt m, Δt n) :=
  ⟨StdSimplex.map f, StdSimplex.continuous_map ℝ _⟩

variable (X : SSet.{0})

def simplexMap {n : ℕ} (x : X _⦋n⦌) : C(Δt n, SSet.toTop.obj X) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom.comp ((SimplexCategory.toTopHomeo ⦋n⦌).symm : C(Δt n, _))

variable {X}

theorem simplexMap_apply {n : ℕ} (x : X _⦋n⦌) (p : Δt n) :
    simplexMap X x p = (SSet.toTop.map (SSet.yonedaEquiv.symm x))
      (SSet.toTopSimplex.inv.app ⦋n⦌ (ULift.up p)) := rfl

theorem simplexMap_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (p : Δt m) :
    simplexMap X (X.map f.op x) p = simplexMap X x (Δmap f p) := by
  change (SSet.toTop.map (SSet.yonedaEquiv.symm (X.map f.op x))) ((SimplexCategory.toTopHomeo ⦋m⦌).symm p) =
    (SSet.toTop.map (SSet.yonedaEquiv.symm x)) ((SimplexCategory.toTopHomeo ⦋n⦌).symm (StdSimplex.map f p))
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply, ← SSet.yonedaEquiv_symm_naturality_left,
    Functor.map_comp]
  rfl


/-- The morphism of simplicial sets attached to a compatible family of continuous maps on
simplices. -/
def descHom {T : Type} [TopologicalSpace T] (g : ∀ n, X _⦋n⦌ → C(Δt n, T))
    (hg : ∀ m n (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌), g m (X.map f.op x) = (g n x).comp (Δmap f)) :
    X ⟶ TopCat.toSSet.obj (TopCat.of T) where
  app k := ↾fun x => (TopCat.toSSetObjEquiv (TopCat.of T) k).symm (g k.unop.len x)
  naturality k k' f := by
    rcases k with ⟨⟨a⟩⟩
    rcases k' with ⟨⟨b⟩⟩
    ext x
    change (TopCat.toSSetObjEquiv (TopCat.of T) _).symm (g b (X.map f.unop.op x)) =
      (TopCat.toSSet.obj (TopCat.of T)).map f.unop.op
        ((TopCat.toSSetObjEquiv (TopCat.of T) _).symm (g a x))
    rw [TopCat.toSSetObjEquiv_symm_naturality, hg]
    rfl

theorem toSSetObjEquiv_homEquiv_app {T : Type} [TopologicalSpace T]
    (G : SSet.toTop.obj X ⟶ TopCat.of T) {n : ℕ} (x : X _⦋n⦌) (p : Δt n) :
    TopCat.toSSetObjEquiv (TopCat.of T) _ ((sSetTopAdj.homEquiv X (TopCat.of T) G).app _ x) p =
      G (simplexMap X x p) := by
  rw [Adjunction.homEquiv_unit]
  have h := sSetTopAdj_unit_app_app_down X (op ⦋n⦌) x
  change G ((ConcreteCategory.hom ((sSetTopAdj.unit.app X).app (op ⦋n⦌) x).down) (ULift.up p)) = _
  rw [h]
  rfl

theorem exists_desc {T : Type} [TopologicalSpace T] (g : ∀ n, X _⦋n⦌ → C(Δt n, T))
    (hg : ∀ m n (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌), g m (X.map f.op x) = (g n x).comp (Δmap f)) :
    ∃ G : C(SSet.toTop.obj X, T), ∀ n (x : X _⦋n⦌), G.comp (simplexMap X x) = g n x := by
  let G := (sSetTopAdj.homEquiv X (TopCat.of T)).symm (descHom g hg)
  refine ⟨G.hom, fun n x => ?_⟩
  ext p
  have h := toSSetObjEquiv_homEquiv_app G x p
  rw [Equiv.apply_symm_apply] at h
  rw [ContinuousMap.comp_apply, ← h]
  change TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋n⦌)
    ((TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋n⦌)).symm (g n x)) p = _
  rw [Equiv.apply_symm_apply]

theorem hom_ext {T : Type} [TopologicalSpace T] {G H : C(SSet.toTop.obj X, T)}
    (h : ∀ n (x : X _⦋n⦌), G.comp (simplexMap X x) = H.comp (simplexMap X x)) : G = H := by
  have : (sSetTopAdj.homEquiv X (TopCat.of T) (TopCat.ofHom G)) =
      (sSetTopAdj.homEquiv X (TopCat.of T) (TopCat.ofHom H)) := by
    ext ⟨⟨n⟩⟩ x
    apply (TopCat.toSSetObjEquiv (TopCat.of T) (op ⦋n⦌)).injective
    ext p
    have h1 := toSSetObjEquiv_homEquiv_app (TopCat.ofHom G) x p
    have h2 := toSSetObjEquiv_homEquiv_app (TopCat.ofHom H) x p
    have h3 : G (simplexMap X x p) = H (simplexMap X x p) := congr($(h n x) p)
    exact (h1.trans h3).trans h2.symm
  have := (sSetTopAdj.homEquiv X (TopCat.of T)).injective this
  ext z
  exact congr($this z)


/-- A type synonym carrying the indiscrete topology (an auxiliary target for descent
arguments). -/
def Indisc (α : Type) : Type := α

local instance (α : Type) : TopologicalSpace (Indisc α) := ⊤

/-- Every point of the realization lies on some simplex. -/
theorem exists_simplexMap_eq (z : SSet.toTop.obj X) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (p : Δt n), simplexMap X x p = z := by
  let G : C(SSet.toTop.obj X, Indisc Prop) :=
    ⟨fun z => ∃ (n : ℕ) (x : X _⦋n⦌) (p : Δt n), simplexMap X x p = z, continuous_top⟩
  let H : C(SSet.toTop.obj X, Indisc Prop) := ⟨fun _ => True, continuous_top⟩
  have := hom_ext (G := G) (H := H) (fun n x => by
    ext p
    exact propext (iff_true_intro ⟨n, x, p, rfl⟩))
  have h : G z = H z := by rw [this]
  change (∃ (n : ℕ) (x : X _⦋n⦌) (p : Δt n), simplexMap X x p = z) = True at h
  exact h ▸ trivial

/-- A map out of the realization is continuous as soon as it is continuous on every simplex. -/
theorem continuous_iff {Y : Type} [TopologicalSpace Y] (F : SSet.toTop.obj X → Y) :
    Continuous F ↔ ∀ (n : ℕ) (x : X _⦋n⦌), Continuous (F ∘ simplexMap X x) := by
  refine ⟨fun hF n x => hF.comp (simplexMap X x).continuous, fun h => ?_⟩
  obtain ⟨G, hG⟩ := exists_desc (fun n x => ⟨F ∘ simplexMap X x, h n x⟩) (fun m n f x => by
    ext p
    exact congrArg F (simplexMap_map f x p))
  have : (G : SSet.toTop.obj X → Y) = F := by
    funext z
    obtain ⟨n, x, p, rfl⟩ := exists_simplexMap_eq z
    exact congr($(hG n x) p)
  exact this ▸ G.continuous

theorem isClosed_iff (A : Set (SSet.toTop.obj X)) :
    IsClosed A ↔ ∀ (n : ℕ) (x : X _⦋n⦌), IsClosed (simplexMap X x ⁻¹' A) := by
  simp only [← isOpen_compl_iff]
  have h1 : IsOpen Aᶜ ↔ Continuous (fun z => z ∈ Aᶜ) := continuous_Prop.symm
  rw [h1, continuous_iff]
  exact forall₂_congr fun n x => continuous_Prop


/-! ### Points of the topological simplex -/

/-- Interior points of the topological simplex: all barycentric coordinates are positive. -/
def simplexInterior (n : ℕ) : Set (Δt n) := {p | ∀ i, 0 < p.weights i}

theorem weights_map_apply {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (q : Δt m)
    (i : Fin (n + 1)) :
    (StdSimplex.map f q).weights i = ∑ j with f j = i, q.weights j := by
  classical
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.single_apply]

theorem weights_map_apply_of_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) (q : Δt m) (j : Fin (m + 1)) :
    (StdSimplex.map f q).weights (f j) = q.weights j := by
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective hf _ _

theorem weights_map_apply_of_notMem_range {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (q : Δt m) {i : Fin (n + 1)} (hi : i ∉ Set.range f) :
    (StdSimplex.map f q).weights i = 0 := by
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ hi

theorem map_mem_simplexInterior_of_surjective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Surjective f) {q : Δt m} (hq : q ∈ simplexInterior m) :
    StdSimplex.map f q ∈ simplexInterior n := by
  classical
  intro i
  obtain ⟨j, rfl⟩ := hf i
  rw [weights_map_apply]
  exact Finset.sum_pos' (fun k _ => (hq k).le) ⟨j, by simp, hq j⟩

theorem Δmap_comp {k m n : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (q : Δt k) :
    Δmap (f ≫ g) q = Δmap g (Δmap f q) := by
  change StdSimplex.map (⇑(ConcreteCategory.hom g) ∘ ⇑(ConcreteCategory.hom f)) q = _
  rw [StdSimplex.map_comp]
  rfl

theorem Δmap_id {n : ℕ} (q : Δt n) : Δmap (𝟙 ⦋n⦌) q = q := by
  change StdSimplex.map id q = q
  exact StdSimplex.map_id q

theorem injective_of_mono {k m : ℕ} (δ : ⦋k⦌ ⟶ ⦋m⦌) [hδ : Mono δ] :
    Function.Injective (ConcreteCategory.hom δ) :=
  SimplexCategory.mono_iff_injective.1 hδ

theorem surjective_of_epi {k m : ℕ} (σ : ⦋k⦌ ⟶ ⦋m⦌) [hσ : Epi σ] :
    Function.Surjective (ConcreteCategory.hom σ) :=
  SimplexCategory.epi_iff_surjective.1 hσ

/-- Every point of a simplex is an interior point of a unique face. -/
theorem exists_mono_interior {m : ℕ} (p : Δt m) :
    ∃ (k : ℕ) (δ : ⦋k⦌ ⟶ ⦋m⦌) (q : Δt k), Mono δ ∧ q ∈ simplexInterior k ∧ p = Δmap δ q := by
  classical
  set S := p.weights.support with hSdef
  have hS : S.Nonempty := p.support_weights_nonempty
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  let e := S.orderEmbOfFin hk
  have hmem : ∀ j, p.weights (e j) ≠ 0 := fun j => Finsupp.mem_support_iff.1 (S.orderEmbOfFin_mem hk j)
  let q : Δt k := ⟨Finsupp.equivFunOnFinite.symm (fun j => p.weights (e j)),
    fun j => p.weights_nonneg _, by
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.coe_equivFunOnFinite_symm]
      have : ∑ j, p.weights (e j) = ∑ i ∈ S, p.weights i := by
        rw [← S.image_orderEmbOfFin_univ hk, Finset.sum_image (fun a _ b _ h => e.injective h)]
      rw [this]
      exact p.total⟩
  refine ⟨k, SimplexCategory.mkHom e.toOrderHom, q, ?_, ?_, ?_⟩
  · rw [SimplexCategory.mono_iff_injective]
    exact e.injective
  · intro j
    exact lt_of_le_of_ne (p.weights_nonneg _) (hmem j).symm
  · ext i
    change p.weights i = (StdSimplex.map e q).weights i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [weights_map_apply_of_injective e.injective]
      rfl
    · rw [weights_map_apply_of_notMem_range _ hi]
      rw [S.range_orderEmbOfFin hk] at hi
      exact Finsupp.notMem_support_iff.1 hi

theorem mem_range_of_weights_ne_zero {k m : ℕ} {δ : ⦋k⦌ ⟶ ⦋m⦌} (q : Δt k) {i : Fin (m + 1)}
    (hi : (Δmap δ q).weights i ≠ 0) : i ∈ Set.range δ := by
  by_contra h
  exact hi (weights_map_apply_of_notMem_range q h)

theorem range_eq_of_interior {k m : ℕ} {δ : ⦋k⦌ ⟶ ⦋m⦌} [Mono δ] {q : Δt k}
    (hq : q ∈ simplexInterior k) :
    Set.range δ = {i | (Δmap δ q).weights i ≠ 0} := by
  have hδ := injective_of_mono δ
  ext i
  refine ⟨?_, mem_range_of_weights_ne_zero q⟩
  rintro ⟨j, rfl⟩
  change (StdSimplex.map δ q).weights _ ≠ 0
  rw [weights_map_apply_of_injective hδ]
  exact (hq j).ne'

/-- Uniqueness of the face of which a point is an interior point. -/
theorem eq_of_Δmap_eq {k k' m : ℕ} {δ : ⦋k⦌ ⟶ ⦋m⦌} {δ' : ⦋k'⦌ ⟶ ⦋m⦌} [hδ : Mono δ]
    [hδ' : Mono δ'] {q : Δt k} {q' : Δt k'} (hq : q ∈ simplexInterior k)
    (hq' : q' ∈ simplexInterior k') (h : Δmap δ q = Δmap δ' q') :
    k = k' := by
  classical
  have hr : Set.range δ = Set.range δ' := by
    rw [range_eq_of_interior hq, range_eq_of_interior hq', h]
  have hi := injective_of_mono δ
  have hi' := injective_of_mono δ'
  have h1 : (Finset.univ.image δ).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hi]; simp
  have h2 : (Finset.univ.image δ').card = k' + 1 := by
    rw [Finset.card_image_of_injective _ hi']; simp
  have h3 : Finset.univ.image δ = Finset.univ.image δ' := by
    apply Finset.coe_injective
    simpa using hr
  rw [h3] at h1
  omega

theorem eq_of_Δmap_eq' {k m : ℕ} {δ δ' : ⦋k⦌ ⟶ ⦋m⦌} [hδ : Mono δ]
    [hδ' : Mono δ'] {q q' : Δt k} (hq : q ∈ simplexInterior k)
    (hq' : q' ∈ simplexInterior k) (h : Δmap δ q = Δmap δ' q') :
    δ = δ' ∧ q = q' := by
  classical
  have hr : Set.range δ = Set.range δ' := by
    rw [range_eq_of_interior hq, range_eq_of_interior hq', h]
  have hi := injective_of_mono δ
  have hi' := injective_of_mono δ'
  have hc : (Finset.univ.image δ).card = k + 1 := by
    rw [Finset.card_image_of_injective _ hi]; simp
  have hsm : StrictMono δ := δ.toOrderHom.monotone.strictMono_of_injective hi
  have hsm' : StrictMono δ' := δ'.toOrderHom.monotone.strictMono_of_injective hi'
  have e1 := Finset.orderEmbOfFin_unique hc (f := δ) (fun j => by simp) hsm
  have e2 := Finset.orderEmbOfFin_unique hc (f := δ') (fun j => by
    have : δ' j ∈ Set.range δ := hr ▸ Set.mem_range_self j
    obtain ⟨j', hj'⟩ := this
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨j', hj'⟩) hsm'
  have hδδ' : δ = δ' := by
    ext j : 3
    exact congrFun (e1.trans e2.symm) j
  subst hδδ'
  refine ⟨rfl, ?_⟩
  ext j
  have := congrArg (fun p : Δt m => p.weights (δ j)) h
  simp only at this
  change (StdSimplex.map δ q).weights (δ j) = (StdSimplex.map δ q').weights (δ j) at this
  rwa [weights_map_apply_of_injective hi, weights_map_apply_of_injective hi] at this


/-! ### Normal forms -/

/-- `(x, r)` is the normal form of the point `q` of the simplex `y`: `x` is non-degenerate,
and for the face `δ` of which `q` is an interior point `q'`, the face `δ^* y` is the degeneracy
`σ^* x` and `r = σ_* q'`. -/
def IsNF {m : ℕ} (y : X _⦋m⦌) (q : Δt m) {n : ℕ} (x : X _⦋n⦌) (r : Δt n) : Prop :=
  x ∈ X.nonDegenerate n ∧ ∃ (k : ℕ) (δ : ⦋k⦌ ⟶ ⦋m⦌) (σ : ⦋k⦌ ⟶ ⦋n⦌) (q' : Δt k),
    Mono δ ∧ Epi σ ∧ q' ∈ simplexInterior k ∧ q = Δmap δ q' ∧ X.map δ.op y = X.map σ.op x ∧
      r = Δmap σ q'

theorem IsNF.exists {m : ℕ} (y : X _⦋m⦌) (q : Δt m) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (r : Δt n), IsNF y q x r := by
  obtain ⟨k, δ, q', hδ, hq', rfl⟩ := exists_mono_interior q
  obtain ⟨n, σ, hσ, ⟨x, hx⟩, h⟩ := X.exists_nonDegenerate (X.map δ.op y)
  exact ⟨n, x, Δmap σ q', hx, k, δ, σ, q', hδ, hσ, hq', rfl, h, rfl⟩

theorem IsNF.interior {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌} {r : Δt n}
    (h : IsNF y q x r) : r ∈ simplexInterior n := by
  obtain ⟨_, k, δ, σ, q', _, hσ, hq', _, _, rfl⟩ := h
  exact map_mem_simplexInterior_of_surjective (surjective_of_epi σ) hq'

theorem IsNF.simplexMap_eq {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌} {r : Δt n}
    (h : IsNF y q x r) : simplexMap X y q = simplexMap X x r := by
  obtain ⟨_, k, δ, σ, q', _, _, _, rfl, h, rfl⟩ := h
  rw [← simplexMap_map, h, simplexMap_map]

theorem IsNF.self {n : ℕ} {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) {r : Δt n}
    (hr : r ∈ simplexInterior n) : IsNF x r x r :=
  ⟨hx, n, 𝟙 _, 𝟙 _, r, inferInstance, inferInstance, hr, (Δmap_id r).symm, rfl,
    (Δmap_id r).symm⟩

theorem IsNF.le {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌} {r : Δt n}
    (h : IsNF y q x r) : n ≤ m := by
  obtain ⟨_, k, δ, σ, q', hδ, hσ, _⟩ := h
  exact (SimplexCategory.le_of_epi σ).trans (SimplexCategory.le_of_mono δ)

theorem IsNF.lt {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌} {r : Δt n}
    (h : IsNF y q x r) (hq : q ∉ simplexInterior m) : n < m := by
  obtain ⟨_, k, δ, σ, q', hδ, hσ, hq', rfl, _⟩ := h
  refine lt_of_le_of_lt (SimplexCategory.le_of_epi σ) (lt_of_le_of_ne
    (SimplexCategory.le_of_mono δ) fun hk => hq ?_)
  subst hk
  have : IsIso δ := (SimplexCategory.isIso_iff_of_mono δ).2 rfl
  rw [SimplexCategory.eq_id_of_isIso δ, Δmap_id]
  exact hq'

theorem IsNF.unique {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌} {r : Δt n}
    {n' : ℕ} {x' : X _⦋n'⦌} {r' : Δt n'} (h : IsNF y q x r) (h' : IsNF y q x' r') :
    (⟨n, x, r⟩ : Σ n, X _⦋n⦌ × Δt n) = ⟨n', x', r'⟩ := by
  obtain ⟨hx, k, δ, σ, q₁, hδ, hσ, hq₁, rfl, hy, rfl⟩ := h
  obtain ⟨hx', k', δ', σ', q₁', hδ', hσ', hq₁', hq, hy', rfl⟩ := h'
  obtain rfl := eq_of_Δmap_eq hq₁ hq₁' hq
  obtain ⟨rfl, rfl⟩ := eq_of_Δmap_eq' hq₁ hq₁' hq
  obtain rfl := X.unique_nonDegenerate_dim _ σ ⟨x, hx⟩ hy σ' ⟨x', hx'⟩ hy'
  have h1 := X.unique_nonDegenerate_simplex _ σ ⟨x, hx⟩ hy σ' ⟨x', hx'⟩ hy'
  have h2 := X.unique_nonDegenerate_map _ σ ⟨x, hx⟩ hy σ' ⟨x', hx'⟩ hy'
  obtain rfl : x = x' := congrArg Subtype.val h1
  subst h2
  rfl

theorem IsNF.of_map {m m' : ℕ} (f : ⦋m⦌ ⟶ ⦋m'⦌) {y : X _⦋m'⦌} {q : Δt m} {n : ℕ}
    {x : X _⦋n⦌} {r : Δt n} (h : IsNF (X.map f.op y) q x r) : IsNF y (Δmap f q) x r := by
  obtain ⟨hx, k, δ, σ, q', hδ, hσ, hq', rfl, hy, rfl⟩ := h
  obtain ⟨k₂, e, μ, he, hμ, hfac⟩ : ∃ (k₂ : ℕ) (e : ⦋k⦌ ⟶ ⦋k₂⦌) (μ : ⦋k₂⦌ ⟶ ⦋m'⦌),
      Epi e ∧ Mono μ ∧ e ≫ μ = δ ≫ f :=
    ⟨_, Limits.factorThruImage (δ ≫ f), Limits.image.ι (δ ≫ f), inferInstance, inferInstance,
      Limits.image.fac (δ ≫ f)⟩
  obtain ⟨n₂, τ, hτ, ⟨x₂, hx₂⟩, h₂⟩ := X.exists_nonDegenerate (X.map μ.op y)
  have h3 : X.map σ.op x = X.map (e ≫ τ).op x₂ := by
    rw [← hy]
    have : X.map δ.op (X.map f.op y) = X.map (δ ≫ f).op y := by
      rw [op_comp, Functor.map_comp_apply]
    rw [this, ← hfac, op_comp, Functor.map_comp_apply, h₂, op_comp,
      Functor.map_comp_apply]
  obtain rfl := X.unique_nonDegenerate_dim _ σ ⟨x, hx⟩ rfl (e ≫ τ) ⟨x₂, hx₂⟩ h3
  have h4 := X.unique_nonDegenerate_simplex _ σ ⟨x, hx⟩ rfl (e ≫ τ) ⟨x₂, hx₂⟩ h3
  have h5 := X.unique_nonDegenerate_map _ σ ⟨x, hx⟩ rfl (e ≫ τ) ⟨x₂, hx₂⟩ h3
  obtain rfl : x = x₂ := congrArg Subtype.val h4
  refine ⟨hx, _, μ, τ, Δmap e q', hμ, hτ,
    map_mem_simplexInterior_of_surjective (surjective_of_epi e) hq', ?_, h₂, ?_⟩
  · rw [← Δmap_comp, ← hfac, Δmap_comp]
  · rw [h5, Δmap_comp]


/-- A chosen normal form of a point of a simplex. -/
def nfAux {m : ℕ} (y : X _⦋m⦌) (q : Δt m) : Σ n, X _⦋n⦌ × Δt n :=
  ⟨(IsNF.exists y q).choose, (IsNF.exists y q).choose_spec.choose,
    (IsNF.exists y q).choose_spec.choose_spec.choose⟩

theorem isNF_nfAux {m : ℕ} (y : X _⦋m⦌) (q : Δt m) :
    IsNF y q (nfAux y q).2.1 (nfAux y q).2.2 :=
  (IsNF.exists y q).choose_spec.choose_spec.choose_spec

theorem nfAux_eq_of_isNF {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌} {r : Δt n}
    (h : IsNF y q x r) : nfAux y q = ⟨n, x, r⟩ :=
  (isNF_nfAux y q).unique h

theorem nfAux_map {m m' : ℕ} (f : ⦋m⦌ ⟶ ⦋m'⦌) (y : X _⦋m'⦌) (q : Δt m) :
    nfAux (X.map f.op y) q = nfAux y (Δmap f q) :=
  (nfAux_eq_of_isNF ((isNF_nfAux (X.map f.op y) q).of_map f)).symm

theorem exists_nf : ∃ G : SSet.toTop.obj X → Σ n, X _⦋n⦌ × Δt n,
    ∀ (m : ℕ) (y : X _⦋m⦌) (q : Δt m), G (simplexMap X y q) = nfAux y q := by
  obtain ⟨G, hG⟩ := exists_desc (T := Indisc (Σ n, X _⦋n⦌ × Δt n))
    (fun m y => ⟨fun q => nfAux y q, continuous_top⟩) (fun m m' f y => by
      ext q
      exact nfAux_map f y q)
  exact ⟨G, fun m y q => congr($(hG m y) q)⟩

variable (X) in
/-- The normal form of a point of the realization: the unique non-degenerate simplex and interior
point of it that represent the point. -/
def nf (z : SSet.toTop.obj X) : Σ n, X _⦋n⦌ × Δt n := (exists_nf (X := X)).choose z

theorem nf_simplexMap {m : ℕ} (y : X _⦋m⦌) (q : Δt m) : nf X (simplexMap X y q) = nfAux y q :=
  (exists_nf (X := X)).choose_spec m y q

theorem nf_simplexMap_of_isNF {m : ℕ} {y : X _⦋m⦌} {q : Δt m} {n : ℕ} {x : X _⦋n⦌}
    {r : Δt n} (h : IsNF y q x r) : nf X (simplexMap X y q) = ⟨n, x, r⟩ := by
  rw [nf_simplexMap, nfAux_eq_of_isNF h]

theorem nf_simplexMap_of_nonDegenerate {n : ℕ} {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n)
    {r : Δt n} (hr : r ∈ simplexInterior n) : nf X (simplexMap X x r) = ⟨n, x, r⟩ :=
  nf_simplexMap_of_isNF (IsNF.self hx hr)

theorem nf_spec (z : SSet.toTop.obj X) :
    (nf X z).2.1 ∈ X.nonDegenerate (nf X z).1 ∧ (nf X z).2.2 ∈ simplexInterior (nf X z).1 ∧
      simplexMap X (nf X z).2.1 (nf X z).2.2 = z := by
  obtain ⟨m, y, q, rfl⟩ := exists_simplexMap_eq z
  rw [nf_simplexMap]
  exact ⟨(isNF_nfAux y q).1, (isNF_nfAux y q).interior, (isNF_nfAux y q).simplexMap_eq.symm⟩

theorem nf_simplexMap_fst_le {m : ℕ} (y : X _⦋m⦌) (q : Δt m) :
    (nf X (simplexMap X y q)).1 ≤ m := by
  rw [nf_simplexMap]
  exact (isNF_nfAux y q).le

theorem nf_simplexMap_fst_lt {m : ℕ} (y : X _⦋m⦌) {q : Δt m} (hq : q ∉ simplexInterior m) :
    (nf X (simplexMap X y q)).1 < m := by
  rw [nf_simplexMap]
  exact (isNF_nfAux y q).lt hq

/-- The open simplices of non-degenerate simplices are disjoint, and a simplex map is injective
on the interior of a non-degenerate simplex. -/
theorem eq_of_simplexMap_eq {n n' : ℕ} {x : X _⦋n⦌} {x' : X _⦋n'⦌} (hx : x ∈ X.nonDegenerate n)
    (hx' : x' ∈ X.nonDegenerate n') {r : Δt n} {r' : Δt n'} (hr : r ∈ simplexInterior n)
    (hr' : r' ∈ simplexInterior n') (h : simplexMap X x r = simplexMap X x' r') :
    (⟨n, x, r⟩ : Σ n, X _⦋n⦌ × Δt n) = ⟨n', x', r'⟩ := by
  rw [← nf_simplexMap_of_nonDegenerate hx hr, h, nf_simplexMap_of_nonDegenerate hx' hr']

end
end Submission.Obl.hs304_sset_realization_cw.NormalForms
