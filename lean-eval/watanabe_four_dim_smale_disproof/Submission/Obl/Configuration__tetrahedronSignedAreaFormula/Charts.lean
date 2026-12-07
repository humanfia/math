import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.Ratios

/-!
# Smooth functions of bounded fractional coordinates

A patch records a smooth expression on a compact set of coordinate values.
Different patches may use different denominators. Products and smooth
composition preserve finite covers by these patches.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Set
open scoped ContDiff

noncomputable section

variable {n : ℕ} {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Fraction.coords {I : Type} (c : I → Fraction n) (x : Eucl n) (i : I) := (c i).val x

def FractionPatch (s : Set (Eucl n)) (f : Eucl n → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → Fraction n) (K : Set (I → ℝ)) (h : (I → ℝ) → F),
    IsCompact K ∧ (∀ x ∈ s, ∀ i, (c i).denominator x ≠ 0) ∧ MapsTo (Fraction.coords c) s K ∧
    (∀ y ∈ K, ContDiffAt ℝ 1 h y) ∧ EqOn f (h ∘ Fraction.coords c) s

namespace FractionPatch

variable {s t : Set (Eucl n)} {f g : Eucl n → F}

theorem mono (h : FractionPatch s f) (ht : t ⊆ s) : FractionPatch t f := by
  obtain ⟨I,iI,c,K,h,hK,hd,hm,hc,he⟩ := h
  exact ⟨I,iI,c,K,h,hK,fun x hx ↦ hd x (ht hx), hm.mono ht Subset.rfl, hc, he.mono ht⟩

theorem congr (h : FractionPatch s f) (he : EqOn g f s) : FractionPatch s g := by
  obtain ⟨I,iI,c,K,h,hK,hd,hm,hc,hf⟩ := h
  exact ⟨I,iI,c,K,h,hK,hd,hm,hc,he.trans hf⟩

theorem comp {t : Set F} {g : F → H} (hf : FractionPatch s f) (ht : IsClosed t)
    (hm : MapsTo f s t) (hg : ∀ y ∈ t, ContDiffAt ℝ 1 g y) : FractionPatch s (g ∘ f) := by
  obtain ⟨I,iI,c,K,h,hK,hd,hKmap,hc,he⟩ := hf
  have hh : ContinuousOn h K := fun y hy ↦ (hc y hy).continuousAt.continuousWithinAt
  refine ⟨I,iI,c,K ∩ h ⁻¹' t,g ∘ h,
    hK.of_isClosed_subset (hh.preimage_isClosed_of_isClosed hK.isClosed ht) inter_subset_left,
    hd, fun x hx ↦ ⟨hKmap hx, by change (h ∘ Fraction.coords c) x ∈ t; rw [← he hx]; exact hm hx⟩,
    fun y hy ↦ (hg _ hy.2).comp y (hc y hy.1), fun x hx ↦ congrArg g (he hx)⟩

theorem prod {g : Eucl n → H} (hf : FractionPatch s f) (hg : FractionPatch s g) :
    FractionPatch s (fun x ↦ (f x, g x)) := by
  obtain ⟨I,iI,c,K,h,hK,hd,hm,hc,he⟩ := hf
  obtain ⟨J,iJ,d,L,k,hL,hD,hM,hC,hE⟩ := hg
  let e := Homeomorph.sumPiEquivProdPi I J (fun _ ↦ ℝ)
  refine ⟨I ⊕ J,inferInstance,Sum.elim c d,e ⁻¹' (K ×ˢ L),
    fun y ↦ (h ((e y).1), k ((e y).2)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e.image_symm]
    exact (hK.prod hL).image e.symm.continuous
  · intro x hx i
    cases i with
    | inl i => exact hd x hx i
    | inr i => exact hD x hx i
  · exact fun x hx ↦ ⟨hm hx, hM hx⟩
  · intro y hy
    apply ContDiffAt.prodMk
    · exact (hc _ hy.1).comp y (contDiffAt_pi.mpr fun i ↦ (contDiff_apply ℝ (fun _ : I ⊕ J ↦ ℝ) (.inl i)).contDiffAt)
    · exact (hC _ hy.2).comp y (contDiffAt_pi.mpr fun i ↦ (contDiff_apply ℝ (fun _ : I ⊕ J ↦ ℝ) (.inr i)).contDiffAt)
  · exact fun x hx ↦ Prod.ext (he hx) (hE hx)

end FractionPatch

/-- A finite open cover on each member of which the given function has an expression
smooth up to the closure in bounded fractional coordinates. -/
def FractionCover (s : Set (Eucl n)) (f : Eucl n → F) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (u : A → Set (Eucl n)), (∀ a, IsOpen (u a)) ∧
    (∀ x ∈ s, ∃ a, x ∈ u a) ∧ ∀ a, FractionPatch (s ∩ u a) f

namespace FractionCover

variable {s t : Set (Eucl n)} {f : Eucl n → F}

theorem of_patch (h : FractionPatch s f) : FractionCover s f :=
  ⟨Unit,inferInstance,fun _ ↦ univ,fun _ ↦ isOpen_univ,
   fun _ _ ↦ ⟨(), trivial⟩, fun _ ↦ h.mono inter_subset_left⟩

theorem mono (h : FractionCover s f) (ht : t ⊆ s) : FractionCover t f := by
  obtain ⟨A,aA,u,ho,hu,hp⟩ := h
  exact ⟨A,aA,u,ho,fun x hx ↦ hu x (ht hx),fun a ↦ (hp a).mono (inter_subset_inter_left _ ht)⟩

theorem congr {g : Eucl n → F} (h : FractionCover s f) (he : EqOn g f s) : FractionCover s g := by
  obtain ⟨A,aA,u,ho,hu,hp⟩ := h
  exact ⟨A,aA,u,ho,hu,fun a ↦ (hp a).congr (he.mono inter_subset_left)⟩

theorem comp {t : Set F} {g : F → H} (hf : FractionCover s f) (ht : IsClosed t)
    (hm : MapsTo f s t) (hg : ∀ y ∈ t, ContDiffAt ℝ 1 g y) : FractionCover s (g ∘ f) := by
  obtain ⟨A,aA,u,ho,hu,hp⟩ := hf
  exact ⟨A,aA,u,ho,hu,fun a ↦ (hp a).comp ht (hm.mono inter_subset_left Subset.rfl) hg⟩

theorem comp_smooth {g : F → H} (hf : FractionCover s f) (hg : ContDiff ℝ 1 g) :
    FractionCover s (g ∘ f) := hf.comp isClosed_univ (mapsTo_univ _ _) (fun _ _ ↦ hg.contDiffAt)

theorem prod {g : Eucl n → H} (hf : FractionCover s f) (hg : FractionCover s g) :
    FractionCover s (fun x ↦ (f x, g x)) := by
  obtain ⟨A,aA,u,ho,hu,hp⟩ := hf
  obtain ⟨B,iB,v,hO,hv,hP⟩ := hg
  refine ⟨A × B,inferInstance,fun i ↦ u i.1 ∩ v i.2, fun _ ↦ (ho _).inter (hO _), ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := hu x hx
    obtain ⟨b,hb⟩ := hv x hx
    exact ⟨(a,b),ha,hb⟩
  · intro i
    exact ((hp i.1).mono (t := s ∩ (u i.1 ∩ v i.2)) fun _ hx ↦ ⟨hx.1,hx.2.1⟩).prod
      ((hP i.2).mono fun _ hx ↦ ⟨hx.1,hx.2.2⟩)

theorem of_cover {A : Type} [Fintype A] (u : A → Set (Eucl n)) (ho : ∀ a, IsOpen (u a))
    (hu : ∀ x ∈ s, ∃ a, x ∈ u a) (h : ∀ a, FractionCover (s ∩ u a) f) : FractionCover s f := by
  classical
  choose B iB v hO hv hp using h
  let (a : A) := iB a
  refine ⟨Sigma B,inferInstance,fun i ↦ u i.1 ∩ v i.1 i.2,
    fun i ↦ (ho _).inter (hO _ _), ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := hu x hx
    obtain ⟨b,hb⟩ := hv a x ⟨hx,ha⟩
    exact ⟨⟨a,b⟩,ha,hb⟩
  · exact fun i ↦ (hp i.1 i.2).mono fun _ hx ↦ ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩

theorem const (y : F) : FractionCover s (fun _ ↦ y) := by
  apply of_patch
  exact ⟨Empty,inferInstance,Empty.elim,{0},fun _ ↦ y,isCompact_singleton,
    fun _ _ i ↦ i.elim,fun _ _ ↦ Subsingleton.elim _ _,fun _ _ ↦ contDiffAt_const,
    fun _ _ ↦ rfl⟩

theorem pi_fin {m : ℕ} {g : Fin m → Eucl n → F} (h : ∀ i, FractionCover s (g i)) :
    FractionCover s (fun x i ↦ g i x) := by
  induction m with
  | zero =>
    exact (const (s := s) (0 : Fin 0 → F)).congr (fun _ _ ↦ Subsingleton.elim _ _)
  | succ m ih =>
    have hh := (h 0).prod (ih (fun i ↦ h i.succ))
    let addHead (p : F × (Fin m → F)) : Fin (m+1) → F := Fin.cons p.1 p.2
    have hc : ContDiff ℝ 1 addHead := contDiff_pi.mpr (Fin.cases contDiff_fst
      (fun i ↦ by simpa only [addHead, Fin.cons_succ, Function.comp_def] using
        ((contDiff_apply ℝ (fun _ : Fin m ↦ F) i).comp (contDiff_snd (E := F)))))
    apply (hh.comp_smooth hc).congr
    intro x _
    funext i
    cases i using Fin.cases <;> simp [addHead]

/-- A bounded collection of fractional coordinates itself gives a patch. -/
theorem coords {I : Type} [Fintype I] (c : I → Fraction n) {K : Set (I → ℝ)}
    (hK : IsCompact K) (hd : ∀ x ∈ s, ∀ i, (c i).denominator x ≠ 0)
    (hm : MapsTo (Fraction.coords c) s K) : FractionCover s (Fraction.coords c) :=
  of_patch ⟨I,inferInstance,c,K,id,hK,hd,hm,fun _ _ ↦ contDiffAt_id,fun _ _ ↦ rfl⟩

/-- A vector of affine functions with a common affine denominator can be
used directly when its values belong to a compact set. -/
theorem affineRatio [FiniteDimensional ℝ F] (L : Eucl n →L[ℝ] F) (v : F)
    (D : Eucl n →L[ℝ] ℝ) (d : ℝ) (hd : ∀ x ∈ s, D x + d ≠ 0)
    {K : Set F} (hK : IsCompact K)
    (hm : MapsTo (fun x ↦ (D x + d)⁻¹ • (L x + v)) s K) :
    FractionCover s (fun x ↦ (D x + d)⁻¹ • (L x + v)) := by
  let e := (Module.finBasis ℝ F).equivFunL
  let c (i : Fin (Module.finrank ℝ F)) : Fraction n :=
    ⟨(ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp L),e v i,D,d⟩
  have he (x : Eucl n) : Fraction.coords c x = e ((D x + d)⁻¹ • (L x + v)) := by
    ext i
    simp [Fraction.coords, Fraction.val, Fraction.denominator, c, div_eq_inv_mul, mul_add]
  refine ((coords c (hK.image e.continuous) (fun x hx _ ↦ hd x hx)
    (fun x hx ↦ ⟨_,hm hx,(he x).symm⟩)).comp_smooth e.symm.contDiff).congr ?_
  intro x _
  simp [Function.comp_apply, he]

theorem linear [FiniteDimensional ℝ F] (L : Eucl n →L[ℝ] F)
    {K : Set F} (hK : IsCompact K) (hm : MapsTo L s K) : FractionCover s (⇑L) := by
  simpa using affineRatio (s := s) L 0 0 1 (by simp) hK (by simpa using hm)

theorem add {g : Eucl n → F} (hf : FractionCover s f) (hg : FractionCover s g) :
    FractionCover s (fun x ↦ f x + g x) :=
  (hf.prod hg).comp_smooth (contDiff_fst.add contDiff_snd)

theorem sub {g : Eucl n → F} (hf : FractionCover s f) (hg : FractionCover s g) :
    FractionCover s (fun x ↦ f x - g x) :=
  (hf.prod hg).comp_smooth (contDiff_fst.sub contDiff_snd)

theorem smul {a : Eucl n → ℝ} (ha : FractionCover s a) (hf : FractionCover s f) :
    FractionCover s (fun x ↦ a x • f x) :=
  (ha.prod hf).comp_smooth (contDiff_fst.smul contDiff_snd)

end FractionCover

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula
