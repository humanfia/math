-- Adapted from: here:o015
import Mathlib

/-! # The subcomplex of simplices with constant low-dimensional faces -/

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

namespace Submission.Lib.SimplicialConnectedCover

universe u
variable {X : SSet.{u}} (x : X _⦋0⦌) (k : ℕ)

/-- The constant simplex at the chosen vertex, in each dimension. -/
abbrev atVertex (d : SimplexCategoryᵒᵖ) : X.obj d :=
  X.map (d.unop.const ⦋0⦌ 0).op x

theorem map_atVertex {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    X.map θ (atVertex x d) = atVertex x e := by
  rw [atVertex, ← Functor.map_comp_apply]
  congr 1

/-- The simplicial connected cover at level `k`. A simplex belongs if all its
restrictions in dimensions at most `k` are constant at the specified vertex. -/
def connectedCover : X.Subcomplex where
  obj d := {s | ∀ (m : ℕ), m ≤ k → ∀ θ : d ⟶ op ⦋m⦌, X.map θ s = atVertex x _}
  map θ s hs m hm φ := by
    rw [← Functor.map_comp_apply]
    exact hs m hm (θ ≫ φ)

/-- The constant simplex lies in every stage. -/
def coverVertexSimplex (d : SimplexCategoryᵒᵖ) : (connectedCover x k).toSSet.obj d :=
  ⟨atVertex x d, fun _ _ θ ↦ map_atVertex x θ⟩

theorem cover_simplex_eq {m : ℕ} (hm : m ≤ k) (s : (connectedCover x k).toSSet _⦋m⦌) :
    s = coverVertexSimplex x k _ := by
  apply Subtype.ext
  change s.val = atVertex x _
  simpa using s.property m hm (𝟙 _)

theorem cover_subsingleton {m : ℕ} (hm : m ≤ k) :
    Subsingleton ((connectedCover x k).toSSet _⦋m⦌) :=
  ⟨fun a b ↦ (cover_simplex_eq x k hm a).trans (cover_simplex_eq x k hm b).symm⟩

/-- A map factors through the connected cover as soon as it is constant on
all simplices of degree at most `k`. -/
def coverLift {Z : SSet.{u}} (f : Z ⟶ X)
    (hf : ∀ (m : ℕ), m ≤ k → ∀ s : Z _⦋m⦌, f.app _ s = atVertex x _) :
    Z ⟶ (connectedCover x k).toSSet :=
  Subcomplex.lift f (by
    rintro d _ ⟨s, rfl⟩ m hm θ
    rw [← NatTrans.naturality_apply]
    exact hf m hm _)

theorem cover_isZero_homology {m : ℕ} (hm : m < k) {C : Type*} [Category* C]
    [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) :
    IsZero ((connectedCover x k).toSSet.homology R (m + 1)) := by
  let K := (connectedCover x k).toSSet
  have : Subsingleton (K _⦋m + 1⦌) := cover_subsingleton x k hm
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    exactAt_iff_of_quasiIsoAt (K.toNormalizedChainComplex R)]
  apply HomologicalComplex.ExactAt.of_isZero
  rw [IsZero.iff_id_eq_zero]
  apply SSet.normalizedChainComplex_hom_ext
  intro s hs
  have h := K.σ_mem_degenerate (0 : Fin (m + 1)) (coverVertexSimplex x k (op ⦋m⦌))
  rw [Subsingleton.elim (K.σ 0 _) s] at h
  exact ((K.mem_degenerate_iff_notMem_nonDegenerate s).mp h hs).elim

/-- The vertex of the connected cover above the chosen vertex of the base. -/
def coverPoint : (connectedCover x k).toSSet _⦋0⦌ :=
  ⟨x, fun _ _ θ ↦ by
    change X.map θ x = X.map _ x
    exact congrArg (fun φ ↦ X.map φ x) (Quiver.Hom.unop_inj (Subsingleton.elim ..))⟩

/-- Pointed simplicial homotopy classes of maps of an `n`-simplex sending the
boundary to `x`. -/
abbrev pointedClasses (n : ℕ) :=
  RelativeMorphism.HomotopyClass (SSet.boundary.{u} n) (Subcomplex.ofSimplex x)
    (SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩)

/-- Postcomposition with the inclusion of the connected cover. -/
def forgetPointed {n : ℕ} (s : (connectedCover x k).toSSet.PtSimplex n (coverPoint x k)) :
    X.PtSimplex n x where
  map := s.map ≫ (connectedCover x k).ι
  comm := by rw [← Category.assoc, s.comm]; simp [coverPoint]

/-- Every pointed simplex of dimension strictly above `k` lives in the connected cover. -/
def liftPointed {n : ℕ} (h : k < n) (s : X.PtSimplex n x) :
    (connectedCover x k).toSSet.PtSimplex n (coverPoint x k) where
  map := coverLift x k s.map fun m hm a ↦ by
    have ha : a ∈ (SSet.boundary n).obj _ := by
      rw [boundary_obj_eq_univ m n (lt_of_le_of_lt hm h)]
      trivial
    exact s.map_eq_of_mem a ha
  comm := by
    apply (cancel_mono (connectedCover x k).ι).mp
    exact s.comm

theorem coverPointed_subsingleton {n : ℕ} (hn : n ≤ k) :
    Subsingleton ((connectedCover x k).toSSet.PtSimplex n (coverPoint x k)) := by
  have := cover_subsingleton x k hn
  constructor
  intro a b
  apply RelativeMorphism.ext
  apply SSet.yonedaEquiv.injective
  exact Subsingleton.elim ..

/-- The lift respects simplicial homotopies relative to the boundary. Each
low-dimensional simplex in the cylinder projects into the boundary of the
domain simplex. -/
def liftPointedHomotopy {n : ℕ} (hn : k < n) {a b : X.PtSimplex n x}
    (H : a.Homotopy b) :
    (liftPointed x k hn a).Homotopy (liftPointed x k hn b) where
  h := coverLift x k H.h fun m hm ⟨s, t⟩ ↦ by
    have hs : s ∈ (SSet.boundary n).obj _ := by
      rw [boundary_obj_eq_univ m n (lt_of_le_of_lt hm hn)]
      trivial
    exact congr($(H.rel).app (op ⦋m⦌) (⟨s, hs⟩, t))
  h₀ := by
    apply (cancel_mono (connectedCover x k).ι).mp
    exact H.h₀
  h₁ := by
    apply (cancel_mono (connectedCover x k).ι).mp
    exact H.h₁
  rel := by
    apply (cancel_mono (connectedCover x k).ι).mp
    exact H.rel

/-- Inclusion induces a bijection on all pointed simplicial homotopy classes
strictly above the cutoff. -/
def coverPointedClassesEquiv {n : ℕ} (hn : k < n) :
    pointedClasses (coverPoint x k) n ≃ pointedClasses x n where
  toFun := Quot.map (forgetPointed x k) fun _ _ ⟨H⟩ ↦ ⟨{
    h := H.h ≫ (connectedCover x k).ι
    h₀ := by rw [← Category.assoc, H.h₀]; rfl
    h₁ := by rw [← Category.assoc, H.h₁]; rfl
    rel := by rw [← Category.assoc, H.rel]; simp [coverPoint]
  }⟩
  invFun := Quot.map (liftPointed x k hn) fun _ _ ⟨H⟩ ↦ ⟨liftPointedHomotopy x k hn H⟩
  left_inv := by
    rintro ⟨f⟩
    apply congrArg (Quot.mk _)
    apply RelativeMorphism.ext
    exact (cancel_mono (connectedCover x k).ι).mp rfl
  right_inv := by
    rintro ⟨f⟩
    rfl

/-- If the ambient simplicial set has horn fillers, so does the cover. Below
the cutoff use a constant filler. In higher degrees every low-dimensional
simplex already lies in the horn. -/
theorem cover_kanComplex [KanComplex X] : KanComplex (connectedCover x k).toSSet := by
  rw [KanComplex.iff]
  intro n i f hf
  by_cases hn : n ≤ k
  · have := cover_subsingleton x k hn
    exact ⟨SSet.const (coverPoint x k), fun j hj ↦
      SSet.yonedaEquiv.injective (Subsingleton.elim ..)⟩
  · obtain ⟨g, hg⟩ := KanComplex.hornFilling (hf.desc ≫ (connectedCover x k).ι)
    refine ⟨coverLift x k g (fun m hm s ↦ ?_), ?_⟩
    · have hs : s ∈ (horn (n + 1) i).obj _ := by
        rw [horn_obj_eq_univ i m (by lia)]
        trivial
      have he := congr($(hg).app (op ⦋m⦌) ⟨s, hs⟩)
      exact he.symm.trans (congrArg Subtype.val (cover_simplex_eq x k hm _))
    · intro j hj
      apply (cancel_mono (connectedCover x k).ι).mp
      change stdSimplex.δ j ≫ g = f j hj ≫ (connectedCover x k).ι
      rw [← horn.ι_ι i j hj, Category.assoc, ← hg, ← Category.assoc, hf.ι_desc]

end Submission.Lib.SimplicialConnectedCover

/-! # Evaluating simplicial maps on unions of faces of a topological simplex -/

open CategoryTheory Opposite SSet Convexity Function Topology
open scoped Simplicial

namespace Submission.Lib.SimplicialConnectedCover

noncomputable section

abbrev GeomSimplex (n : ℕ) := StdSimplex ℝ (Fin (n+1))

variable {n m d : ℕ}

private theorem map_simplex_injective {A B : Type*} {f : A → B} (hf : Injective f) :
    Injective (StdSimplex.map (R := ℝ) f) := fun _ _ h ↦
  StdSimplex.ext (Finsupp.mapDomain_injective hf (congrArg StdSimplex.weights h))

private theorem supportCard (p : GeomSimplex n) :
    p.weights.support.card = p.weights.support.card - 1 + 1 := by
  have := Finset.card_pos.mpr p.support_weights_nonempty
  omega

/-- The geometric simplex with vertices the positive coordinates of a point. -/
private def supportVertices (p : GeomSimplex n) :
    ⦋p.weights.support.card - 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk <| (p.weights.support.orderEmbOfFin (supportCard p)).toOrderHom

private lemma supportVertices_injective (p : GeomSimplex n) :
    Injective (supportVertices p) :=
  (p.weights.support.orderEmbOfFin (supportCard p)).injective

private lemma supportVertices_range (p : GeomSimplex n) :
    Set.range (supportVertices p) = (p.weights.support : Set _) :=
  p.weights.support.range_orderEmbOfFin (supportCard p)

private lemma exists_supportPoint (p : GeomSimplex n) :
    ∃ q, StdSimplex.map (supportVertices p) q = p := by
  apply (StdSimplex.mem_range_map_iff ..).mpr
  rw [supportVertices_range]
  simp

private def supportPoint (p : GeomSimplex n) := (exists_supportPoint p).choose

/-- A map of ordinals whose image contains the support of `p` contains its
support face. Choose a preimage for each of the strictly ordered vertices. -/
private theorem support_factors (p : GeomSimplex n) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hp : p ∈ Set.range (StdSimplex.map f)) :
    ∃ l : ⦋p.weights.support.card - 1⦌ ⟶ ⦋m⦌, l ≫ f = supportVertices p := by
  have hs : Set.range (supportVertices p) ⊆ Set.range f := by
    rw [supportVertices_range]
    intro a ha
    by_contra h
    exact Finsupp.mem_support_iff.mp ha ((StdSimplex.mem_range_map_iff f p).mp hp a h)
  choose v hv using fun j ↦ hs (Set.mem_range_self j)
  have hstrict : StrictMono (supportVertices p) :=
    (p.weights.support.orderEmbOfFin (supportCard p)).strictMono
  refine ⟨SimplexCategory.Hom.mk ⟨v, fun a b hab ↦ ?_⟩, ?_⟩
  · obtain rfl | h := hab.eq_or_lt
    · rfl
    · by_contra! h'
      have h'' : f (v b) ≤ f (v a) := f.toOrderHom.monotone h'.le
      exact (hstrict h).not_ge (by simpa only [hv] using h'')
  · ext j : 3
    exact hv j

variable (A : (Δ[n] : SSet.{0}).Subcomplex)

/-- The union in the standard topological simplex of the faces belonging to `A`. -/
def geometricCarrier : Set (GeomSimplex n) :=
  {p | stdSimplex.objEquiv.symm (supportVertices p) ∈ A.obj _}

private lemma mem_carrier_of_map {f : ⦋m⦌ ⟶ ⦋n⦌}
    (hf : stdSimplex.objEquiv.symm f ∈ A.obj _) (s : GeomSimplex m) :
    StdSimplex.map f s ∈ geometricCarrier A := by
  obtain ⟨l, hl⟩ := support_factors _ f ⟨s, rfl⟩
  change stdSimplex.objEquiv.symm (supportVertices (StdSimplex.map f s)) ∈ A.obj _
  rw [← hl]
  exact A.map l.op hf

/-- A simplex in the subcomplex, evaluated as a continuous map into its carrier. -/
def faceChart (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj _) :
    C(GeomSimplex m, geometricCarrier A) :=
  ⟨fun s ↦ ⟨_, mem_carrier_of_map A hf s⟩, (StdSimplex.continuous_map ℝ f).subtype_mk _⟩

variable {A} {X : TopCat.{0}} (g : A.toSSet ⟶ TopCat.toSSet.obj X)

private def evalFace (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj _) :
    C(GeomSimplex m, X) :=
  X.toSSetObjEquiv _ (g.app _ ⟨stdSimplex.objEquiv.symm f, hf⟩)

private theorem evalFace_comp (l : ⦋d⦌ ⟶ ⦋m⦌) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ A.obj _) (s : GeomSimplex d) :
    evalFace g (l ≫ f) (A.map l.op hf) s = evalFace g f hf (StdSimplex.map l s) := by
  let a : A.toSSet _⦋m⦌ := ⟨stdSimplex.objEquiv.symm f, hf⟩
  change X.toSSetObjEquiv (op ⦋d⦌) (g.app _ (A.toSSet.map l.op a)) s = _
  rw [g.naturality_apply]
  rfl

private def faceValue (p : geometricCarrier A) : X :=
  evalFace g (supportVertices p.val) p.property (supportPoint p.val)

private lemma faceValue_chart_of_injective (f : ⦋m⦌ ⟶ ⦋n⦌) (hinj : Injective f)
    (hf : stdSimplex.objEquiv.symm f ∈ A.obj _) (s : GeomSimplex m) :
    faceValue g (faceChart A f hf s) = evalFace g f hf s := by
  let p := StdSimplex.map f s
  obtain ⟨l, hl⟩ := support_factors p f ⟨s, rfl⟩
  have he : StdSimplex.map l (supportPoint p) = s := by
    apply map_simplex_injective hinj
    rw [← StdSimplex.map_comp]
    change StdSimplex.map (l ≫ f) (supportPoint p) = p
    rw [hl]
    exact (exists_supportPoint p).choose_spec
  have h := evalFace_comp g l f hf (supportPoint p)
  simp only [he] at h
  simp only [hl] at h
  exact h

/-- All characteristic simplices, including degenerate ones, evaluate to
the prescribed singular simplex. -/
private lemma faceValue_chart (f : ⦋m⦌ ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ A.obj _) (s : GeomSimplex m) :
    faceValue g (faceChart A f hf s) = evalFace g f hf s := by
  let r := (Limits.image f).len
  let e : ⦋m⦌ ⟶ ⦋r⦌ := Limits.factorThruImage f
  let i : ⦋r⦌ ⟶ ⦋n⦌ := Limits.image.ι f
  have he : e ≫ i = f := Limits.image.fac f
  have : IsSplitEpi e := isSplitEpi_of_epi e
  have hi : stdSimplex.objEquiv.symm i ∈ A.obj _ := by
    have h : section_ e ≫ f = i := by rw [← he, IsSplitEpi.id_assoc]
    rw [← h]
    exact A.map (section_ e).op hf
  have h := evalFace_comp g e i hi s
  simp only [he] at h
  rw [h]
  convert faceValue_chart_of_injective g i
    (SimplexCategory.mono_iff_injective.mp (inferInstanceAs (Mono (Limits.image.ι f)))) hi
    (StdSimplex.map e s) using 2
  apply Subtype.ext
  change StdSimplex.map f s = StdSimplex.map i (StdSimplex.map e s)
  rw [← StdSimplex.map_comp]
  exact congrArg (fun φ : ⦋m⦌ ⟶ ⦋n⦌ ↦ StdSimplex.map φ s) he.symm

variable (A) in
private abbrev ChartIndex :=
  Σ m : Fin (n+1), {f : ⦋m.val⦌ ⟶ ⦋n⦌ // stdSimplex.objEquiv.symm f ∈ A.obj _}

private def chartMap : (Σ c : ChartIndex A, GeomSimplex c.1.val) → geometricCarrier A :=
  fun ⟨⟨_, ⟨f, hf⟩⟩, s⟩ ↦ faceChart A f hf s

private lemma chartMap_quotient : IsQuotientMap (chartMap (A := A)) := by
  have hc : Continuous (chartMap (A := A)) := continuous_sigma fun ⟨_, ⟨f, hf⟩⟩ ↦
    (faceChart A f hf).continuous
  have : T2Space (GeomSimplex n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply hc.isClosedMap.isQuotientMap hc
  intro p
  have hcard := p.val.weights.support.card_le_univ
  simp only [Fintype.card_fin] at hcard
  refine ⟨⟨⟨⟨p.val.weights.support.card - 1, by omega⟩, supportVertices p.val, p.property⟩,
    supportPoint p.val⟩, Subtype.ext ?_⟩
  exact (exists_supportPoint p.val).choose_spec

/-- Glue the singular simplices of a map out of a subcomplex of `Δ[n]`
to a continuous map on its geometric carrier. -/
def evalCarrier : C(geometricCarrier A, X) where
  toFun := faceValue g
  continuous_toFun := by
    apply chartMap_quotient.continuous_iff.mpr
    apply continuous_sigma
    intro ⟨m, f, hf⟩
    simpa only [Function.comp_apply, chartMap, faceValue_chart] using (evalFace g f hf).continuous

theorem evalCarrier_faceChart (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : stdSimplex.objEquiv.symm f ∈ A.obj _)
    (s : GeomSimplex m) :
    evalCarrier g (faceChart A f hf s) = X.toSSetObjEquiv _ (g.app _ ⟨_, hf⟩) s :=
  faceValue_chart g f hf s

theorem mem_geometricCarrier_horn {i : Fin (n + 2)} (p : GeomSimplex (n + 1)) :
    p ∈ geometricCarrier (horn (n + 1) i) ↔ ∃ j ≠ i, p.weights j = 0 := by
  unfold geometricCarrier
  change stdSimplex.objEquiv.symm (supportVertices p) ∈ (horn _ i).obj _ ↔ _
  rw [mem_horn_iff_notMem_range]
  change (∃ j, ∃ _ : j ≠ i, j ∉ Set.range (supportVertices p)) ↔ _
  simp [supportVertices_range]

theorem mem_geometricCarrier_boundary (p : GeomSimplex n) :
    p ∈ geometricCarrier (SSet.boundary n) ↔ ∃ j, p.weights j = 0 := by
  change stdSimplex.objEquiv.symm (supportVertices p) ∈ (SSet.boundary n).obj _ ↔ _
  rw [mem_boundary_iff_notMem_range]
  change (∃ j, j ∉ Set.range (supportVertices p)) ↔ _
  simp [supportVertices_range]

end
end Submission.Lib.SimplicialConnectedCover

/-! # Horn fillers for singular simplices -/

open CategoryTheory Opposite SSet Convexity
open scoped Simplicial

namespace Submission.Lib.SimplicialConnectedCover

noncomputable section
variable {n : ℕ} (i : Fin (n + 2))

private theorem otherVertices_nonempty : (Finset.univ.erase i).Nonempty :=
  ⟨i.succAbove 0, Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩⟩

private def leastWeight (p : GeomSimplex (n + 1)) : ℝ :=
  (Finset.univ.erase i).inf' (otherVertices_nonempty i) p.weights

private theorem leastWeight_nonneg (p : GeomSimplex (n + 1)) : 0 ≤ leastWeight i p :=
  Finset.le_inf' _ _ fun j _ ↦ p.weights_nonneg j

private theorem leastWeight_le (p : GeomSimplex (n + 1)) (j : Fin (n + 2)) (hj : j ≠ i) :
    leastWeight i p ≤ p.weights j :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

private theorem continuous_leastWeight : Continuous (leastWeight i) :=
  Continuous.finset_inf'_apply (otherVertices_nonempty i)
    (fun j _ ↦ StdSimplex.continuous_weights_apply ℝ j)

/-- Remove the least of the weights away from `i` from each such coordinate
and add their total to the `i`th coordinate. -/
private def hornProjection (p : GeomSimplex (n + 1)) : GeomSimplex (n + 1) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    p.weights j - leastWeight i p + (if j = i then (n + 2 : ℕ) * leastWeight i p else 0)
  nonneg j := by
    change 0 ≤ p.weights j - _ + (if j = i then _ else 0)
    split_ifs with h
    · have hp := p.weights_nonneg j
      have ht := leastWeight_nonneg i p
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast
      nlinarith [mul_nonneg hn ht]
    · simpa using sub_nonneg.mpr (leastWeight_le i p j h)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ j : Fin (n + 2), (p.weights j - leastWeight i p +
      (if j = i then ((n+2 : ℕ) : ℝ) * leastWeight i p else 0)) = 1
    simp only [Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, StdSimplex.total_of_fintype]
    ring

private theorem hornProjection_mem (p : GeomSimplex (n + 1)) :
    hornProjection i p ∈ geometricCarrier (horn (n + 1) i) := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (otherVertices_nonempty i) p.weights
  have hji := (Finset.mem_erase.mp hj).1
  exact (mem_geometricCarrier_horn _).mpr ⟨j, hji, by simp [hornProjection, leastWeight, he, hji]⟩

private theorem hornProjection_on_horn (p : geometricCarrier (horn (n + 1) i)) :
    hornProjection i p.val = p.val := by
  obtain ⟨j, hj, hzero⟩ := (mem_geometricCarrier_horn _).mp p.property
  have ht : leastWeight i p.val = 0 :=
    le_antisymm ((leastWeight_le i p.val j hj).trans_eq hzero) (leastWeight_nonneg i _)
  ext j
  simp [hornProjection, ht]

/-- A continuous retraction of a topological simplex onto any one of its horns. -/
def retractHorn : C(GeomSimplex (n + 1), geometricCarrier (horn (n + 1) i)) where
  toFun p := ⟨hornProjection i p, hornProjection_mem i p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro j
    change Continuous fun p : GeomSimplex (n + 1) ↦
      p.weights j - leastWeight i p + (if j = i then (n+2 : ℕ) * leastWeight i p else 0)
    have ht := continuous_leastWeight i
    split_ifs <;> fun_prop

/-- Every singular simplicial set fills horns. -/
theorem singular_kanComplex (X : TopCat.{0}) : KanComplex (TopCat.toSSet.obj X) := by
  rw [KanComplex.iff]
  intro n i f hf
  let F := (evalCarrier hf.desc).comp (retractHorn i)
  refine ⟨yonedaEquiv.symm ((X.toSSetObjEquiv _).symm F), fun j hj ↦ ?_⟩
  apply yonedaEquiv.injective
  apply (X.toSSetObjEquiv _).injective
  ext p
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_δ_apply,
    Equiv.apply_symm_apply]
  let q := horn.face i j hj
  have hq : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈ (horn _ i).obj _ := q.property
  let c := faceChart (horn _ i) (SimplexCategory.δ j) hq p
  have hc : retractHorn i c.val = c := Subtype.ext (hornProjection_on_horn i c)
  change evalCarrier hf.desc (retractHorn i c.val) = _
  rw [hc, evalCarrier_faceChart]
  have he := congrArg yonedaEquiv (hf.ι_desc j hj)
  rw [yonedaEquiv_comp, horn.yonedaEquiv_ι] at he
  exact congrArg (fun s ↦ X.toSSetObjEquiv (op ⦋n⦌) s p) he

end
end Submission.Lib.SimplicialConnectedCover
