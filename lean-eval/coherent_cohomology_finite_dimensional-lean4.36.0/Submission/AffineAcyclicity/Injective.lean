import Submission.Noetherian
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.Sheaves.LocallySurjective

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian
open AlgebraicGeometry
open PrimeSpectrum

namespace Submission.AffineAcyclicity

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R]
variable {I : Type} [AddCommGroup I] [Module R I]

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_fraction_cover
    [IsNoetherianRing R]
    (U : Opens (PrimeSpectrum.Top R))
    (s : (structureSheafInType R I).obj.obj (op U)) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → I) (b : ι → R)
      (ibU : ∀ i, basicOpen (b i) ≤ U),
      U ≤ ⨆ i, basicOpen (b i) ∧
        ∀ i, (structureSheafInType R I).presheaf.map (ibU i).hom.op s =
          StructureSheaf.const (a i) (b i) _ le_rfl := by
  letI : NoetherianSpace (PrimeSpectrum.Top R) := by
    change NoetherianSpace (PrimeSpectrum R)
    infer_instance
  choose g hxg igU f H using fun x : U =>
    StructureSheaf.exists_const U s x.1 x.2
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (U : Set (PrimeSpectrum.Top R))).elim_finite_subcover
    (fun i => (basicOpen (g i) : Set (PrimeSpectrum R)))
    (fun _ => (basicOpen _).2)
    (fun x hx => Set.mem_iUnion_of_mem ⟨x, hx⟩ (hxg _))
  refine ⟨t, inferInstance, fun i => f i.1, fun i => g i.1,
    fun i => igU i.1, ?_, fun i => ?_⟩
  · intro x hx
    rw [Opens.mem_iSup]
    have hxt := ht hx
    simp only [Set.mem_iUnion] at hxt
    obtain ⟨i, hi, hxi⟩ := hxt
    exact ⟨⟨i, hi⟩, hxi⟩
  · exact (H i.1).symm

lemma fraction_relation_mem_radical
    (U : Opens (PrimeSpectrum.Top R)) (s : (structureSheafInType R I).obj.obj (op U))
    {a₁ a₂ : I} {b₁ b₂ : R}
    (h₁ : basicOpen b₁ ≤ U) (h₂ : basicOpen b₂ ≤ U)
    (e₁ : (structureSheafInType R I).presheaf.map h₁.hom.op s =
      StructureSheaf.const a₁ b₁ _ le_rfl)
    (e₂ : (structureSheafInType R I).presheaf.map h₂.hom.op s =
      StructureSheaf.const a₂ b₂ _ le_rfl) :
    b₁ * b₂ ∈ ((⊥ : Submodule R I).colon {b₂ • a₁ - b₁ • a₂}).radical := by
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  by_contra hprod
  have hp₁ : p ∈ basicOpen b₁ := by
    rw [PrimeSpectrum.mem_basicOpen]
    exact fun hb₁ => hprod (Ideal.mul_mem_right b₂ p.asIdeal hb₁)
  have hp₂ : p ∈ basicOpen b₂ := by
    rw [PrimeSpectrum.mem_basicOpen]
    exact fun hb₂ => hprod (Ideal.mul_mem_left p.asIdeal b₁ hb₂)
  have heq₁ := congrArg (fun z => z.1 ⟨p, hp₁⟩) e₁
  have heq₂ := congrArg (fun z => z.1 ⟨p, hp₂⟩) e₂
  change s.1 ⟨p, h₁ hp₁⟩ = LocalizedModule.mk a₁ ⟨b₁, hp₁⟩ at heq₁
  change s.1 ⟨p, h₂ hp₂⟩ = LocalizedModule.mk a₂ ⟨b₂, hp₂⟩ at heq₂
  have heq : LocalizedModule.mk a₁ ⟨b₁, hp₁⟩ =
      LocalizedModule.mk a₂ ⟨b₂, hp₂⟩ := heq₁.symm.trans heq₂
  obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.mp heq
  have hzero : (c : R) • (b₂ • a₁ - b₁ • a₂) = 0 := by
    simpa [smul_sub, smul_smul, Submonoid.smul_def] using sub_eq_zero.mpr hc
  have hcann : (c : R) ∈ (⊥ : Submodule R I).colon {b₂ • a₁ - b₁ • a₂} := by
    rw [Submodule.mem_colon]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simpa [hx] using hzero
  have hcp : (c : R) ∈ p.asIdeal := by
    rw [PrimeSpectrum.mem_zeroLocus] at hp
    exact hp hcann
  exact c.2 hcp

end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity
noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_normalized_fraction_cover
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {I : Type} [AddCommGroup I] [Module R I]
    (U : Opens (PrimeSpectrum.Top R))
    (s : (structureSheafInType R I).obj.obj (op U)) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → I) (b : ι → R)
      (ibU : ∀ i, basicOpen (b i) ≤ U),
      U ≤ ⨆ i, basicOpen (b i) ∧
        (∀ i j, b j • a i = b i • a j) ∧
          ∀ i, (structureSheafInType R I).presheaf.map (ibU i).hom.op s =
            StructureSheaf.const (a i) (b i) _ le_rfl := by
  obtain ⟨ι, hι, a, b, ibU, hcover, hs⟩ := exists_finite_fraction_cover U s
  letI := hι
  have hrad (i j : ι) :
      b i * b j ∈ ((⊥ : Submodule R I).colon {b j • a i - b i • a j}).radical :=
    fraction_relation_mem_radical U s (ibU i) (ibU j) (hs i) (hs j)
  choose n hn using fun i j => Ideal.mem_radical_iff.mp (hrad i j)
  let N := Finset.univ.sup fun i : ι => Finset.univ.sup fun j : ι => n i j + 1
  refine ⟨ι, hι, fun i => b i ^ N • a i, fun i => b i ^ (N + 1),
    fun i => by simpa using ibU i, ?_, ?_, fun i => ?_⟩
  · simpa using hcover
  · intro i j
    have hnle : n i j + 1 ≤ N :=
      (Finset.le_sup (s := Finset.univ) (f := fun i : ι =>
        Finset.univ.sup fun j : ι => n i j + 1) (Finset.mem_univ i)).trans'
          (Finset.le_sup (s := Finset.univ) (f := fun j : ι => n i j + 1)
            (Finset.mem_univ j))
    have hzero : (b i * b j) ^ n i j • (b j • a i - b i • a j) = 0 := by
      have hmem := hn i j
      rw [Submodule.mem_colon_singleton] at hmem
      simpa using hmem
    dsimp
    convert_to (b i * b j) ^ N • b j • a i =
      (b i * b j) ^ N • b i • a j
    · module
    · module
    have hnle' : n i j ≤ N := (Nat.le_succ _).trans hnle
    have heq : (b i * b j) ^ n i j • b j • a i =
        (b i * b j) ^ n i j • b i • a j := by
      rw [← sub_eq_zero]
      simpa [smul_sub, smul_smul] using hzero
    rw [← Nat.sub_add_cancel hnle', pow_add, mul_smul, mul_smul, heq]
  · apply Subtype.ext
    funext x
    have hopen : (basicOpen (b i ^ (N + 1)) : Opens (PrimeSpectrum.Top R)) =
        basicOpen (b i) := by
      exact PrimeSpectrum.basicOpen_pow (b i) (N + 1) (Nat.zero_lt_succ N)
    have hx : x.1 ∈ basicOpen (b i) := hopen ▸ x.2
    have heval := congrArg (fun z => z.1 ⟨x.1, hx⟩) (hs i)
    change s.1 ⟨x.1, ibU i hx⟩ = LocalizedModule.mk (a i) ⟨b i, hx⟩ at heval
    change s.1 ⟨x.1, _⟩ =
      LocalizedModule.mk (b i ^ N • a i) ⟨b i ^ (N + 1), x.2⟩
    rw [heval]
    apply LocalizedModule.mk_eq.mpr
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def]
    rw [pow_succ, mul_smul]
    rw [smul_comm]


end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity
noncomputable section
open scoped BigOperators

lemma generator_smul_linearCombination_eq
    {R : Type} [CommRing R] {I : Type} [AddCommGroup I] [Module R I]
    {ι : Type} [Fintype ι] (a : ι → I) (b : ι → R)
    (h : ∀ i j, b j • a i = b i • a j)
    (i : ι) (x : ι →₀ R) :
    b i • (Finsupp.linearCombination R a) x =
      (Finsupp.linearCombination R b x) • a i := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j c x hj hc ih =>
      simp only [map_add, Finsupp.linearCombination_single, smul_add, add_smul, ih]
      congr 1
      rw [smul_smul]
      rw [mul_comm (b i) c, mul_smul, ← h i j, ← mul_smul]
      simp

lemma span_smul_linearCombination_eq_zero
    {R : Type} [CommRing R] {I : Type} [AddCommGroup I] [Module R I]
    {ι : Type} [Fintype ι] (a : ι → I) (b : ι → R)
    (h : ∀ i j, b j • a i = b i • a j)
    (x : ι →₀ R) (hx : Finsupp.linearCombination R b x = 0)
    {r : R} (hr : r ∈ Ideal.span (Set.range b)) :
    r • (Finsupp.linearCombination R a x) = 0 := by
  have hle : Ideal.span (Set.range b) ≤
      (⊥ : Submodule R I).colon {(Finsupp.linearCombination R a) x} := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply (Submodule.mem_colon_singleton).2
    simpa [hx] using generator_smul_linearCombination_eq a b h i x
  have := hle hr
  rw [Submodule.mem_colon_singleton] at this
  simpa using this

set_option backward.isDefEq.respectTransparency false in
lemma artin_rees_ker_le
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {I : Type} [AddCommGroup I] [Module R I]
    {ι : Type} [Fintype ι] (a : ι → I) (b : ι → R)
    (h : ∀ i j, b j • a i = b i • a j) :
    let α := Finsupp.linearCombination R a
    let β := Finsupp.linearCombination R b
    let J := Ideal.span (Set.range b)
    ∃ k : ℕ,
      (β.domRestrict (J ^ (k + 1) • ⊤)).ker ≤
        (α.domRestrict (J ^ (k + 1) • ⊤)).ker := by
  dsimp
  let α := Finsupp.linearCombination R a
  let β := Finsupp.linearCombination R b
  let J := Ideal.span (Set.range b)
  haveI : Module.Finite R (ι →₀ R) := by infer_instance
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul J β.ker
  let L : Submodule R (ι →₀ R) := J ^ (k + 1) • ⊤
  refine ⟨k, ?_⟩
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hxβ : x.1 ∈ β.ker := by
    rw [LinearMap.mem_ker]
    exact hx
  have hxinf : x.1 ∈ J ^ (k + 1) • ⊤ ⊓ β.ker := ⟨x.2, hxβ⟩
  rw [hk (k + 1) (Nat.le_succ k)] at hxinf
  have hxsmul : x.1 ∈ J • (J ^ k • ⊤ ⊓ β.ker) := by
    simpa using hxinf
  apply Submodule.smul_induction_on (p := fun z => α z = 0) hxsmul
  · intro r hr y hy
    change α (r • y) = 0
    rw [map_smul]
    apply span_smul_linearCombination_eq_zero a b h y
    · exact (hy.2 : y ∈ β.ker)
    · exact hr
  · intro y z hy hz
    change α (y + z) = 0
    rw [map_add, hy, hz, add_zero]

end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity
noncomputable section

noncomputable def linearMapRangeLift
    {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (h : f.ker ≤ g.ker) :
    f.range →ₗ[R] P :=
  (Submodule.liftQ f.ker g h).comp (LinearMap.quotKerEquivRange f).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma linearMapRangeLift_apply
    {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (h : f.ker ≤ g.ker) (x : M) :
    linearMapRangeLift f g h ⟨f x, ⟨x, rfl⟩⟩ = g x := by
  change (f.ker.liftQ g h)
    (f.quotKerEquivRange.symm ⟨f x, LinearMap.mem_range_self f x⟩) = g x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  exact Submodule.liftQ_apply f.ker g x

end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity
noncomputable section
open CategoryTheory

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 0 in
lemma exists_extension_of_normalized_cover
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {I : Type} [AddCommGroup I] [Module R I]
    [Injective (ModuleCat.of R I)]
    {ι : Type} [Fintype ι] (a : ι → I) (b : ι → R)
    (h : ∀ i j, b j • a i = b i • a j) :
    ∃ (e : I) (k : ℕ), ∀ i,
      b i ^ (k + 2) • e = b i ^ (k + 1) • a i := by
  let α := Finsupp.linearCombination R a
  let β := Finsupp.linearCombination R b
  let J := Ideal.span (Set.range b)
  obtain ⟨k, hker⟩ := artin_rees_ker_le a b h
  let L : Submodule R (ι →₀ R) := J ^ (k + 1) • ⊤
  let f := β.domRestrict L
  let g := α.domRestrict L
  have hker' : f.ker ≤ g.ker := by
    simpa [f, g, L, α, β, J] using hker
  let φ : f.range →ₗ[R] I := linearMapRangeLift (R := R) (M := L) (N := R) (P := I) f g hker'
  letI : Mono (ModuleCat.ofHom (Submodule.subtype f.range)) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  let extension : ModuleCat.of R R ⟶ ModuleCat.of R I :=
    Injective.factorThru (ModuleCat.ofHom φ)
      (ModuleCat.ofHom (Submodule.subtype f.range))
  refine ⟨extension 1, k, fun i => ?_⟩
  have hbi : b i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  have hpow : b i ^ (k + 1) ∈ J ^ (k + 1) := Ideal.pow_mem_pow hbi _
  have hxmem : b i ^ (k + 1) • Finsupp.single i 1 ∈ L :=
    Submodule.smul_mem_smul hpow Submodule.mem_top
  let x : L := ⟨b i ^ (k + 1) • Finsupp.single i 1, hxmem⟩
  have hextCat : ModuleCat.ofHom (Submodule.subtype f.range) ≫ extension =
      ModuleCat.ofHom φ := by
    dsimp [extension]
    exact Injective.comp_factorThru (ModuleCat.ofHom φ)
      (ModuleCat.ofHom (Submodule.subtype f.range))
  have hext := ConcreteCategory.congr_hom hextCat ⟨f x, ⟨x, rfl⟩⟩
  have hext' : extension (f x) = φ ⟨f x, ⟨x, rfl⟩⟩ := by
    exact hext
  rw [linearMapRangeLift_apply] at hext'
  change extension (β x.1) = α x.1 at hext'
  dsimp [x] at hext'
  simp only [map_smul] at hext'
  have hβ : β (Finsupp.single i 1) = b i := by simp [β]
  have hα : α (Finsupp.single i 1) = a i := by simp [α]
  rw [hβ, hα] at hext'
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, mul_smul,
    ← extension.hom.map_smul]
  simpa [Algebra.smul_def] using hext'

end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry PrimeSpectrum

set_option backward.isDefEq.respectTransparency false in
lemma exists_global_structure_section
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {I : Type} [AddCommGroup I] [Module R I]
    [Injective (ModuleCat.of R I)]
    (U : Opens (PrimeSpectrum.Top R))
    (s : (structureSheafInType R I).obj.obj (op U)) :
    ∃ e : I, StructureSheaf.toOpenₗ R I U e = s := by
  obtain ⟨ι, hι, a, b, ibU, hcover, hab, hs⟩ :=
    exists_finite_normalized_fraction_cover U s
  letI := hι
  obtain ⟨e, k, he⟩ := exists_extension_of_normalized_cover a b hab
  refine ⟨e, ?_⟩
  apply (structureSheafInType R I).eq_of_locally_eq'
    (fun i => basicOpen (b i)) U (fun i => homOfLE (ibU i)) hcover
  intro i
  change StructureSheaf.const e 1 (basicOpen (b i)) (by simp) =
    (structureSheafInType R I).presheaf.map (ibU i).hom.op s
  rw [hs i]
  apply Subtype.ext
  funext x
  apply LocalizedModule.mk_eq.mpr
  let c : x.1.asIdeal.primeCompl :=
    ⟨b i ^ (k + 1), fun hc => x.2 (x.1.isPrime.mem_of_pow_mem (k + 1) hc)⟩
  refine ⟨c, ?_⟩
  simpa [c, Submonoid.smul_def, smul_smul,
    show k + 2 = (k + 1) + 1 by omega, pow_succ] using he i

end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem isFlasque_tilde_of_injective
    (R : CommRingCat.{0}) [IsNoetherianRing R]
    (I : ModuleCat R) [Injective I] :
    TopCat.Presheaf.IsFlasque (X := Spec R) (tilde I).sheaf.obj := by
  constructor
  intro U V i
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  let E := tilde.modulesSpecToSheafIso I
  let sM : (modulesSpecToSheaf.obj (tilde I)).obj.obj V := s
  let sStruct : (structureSheafInType R I).obj.obj V := E.hom.app V sM
  obtain ⟨e, he⟩ := exists_global_structure_section (unop V) sStruct
  refine ⟨tilde.toOpen I (unop U) e, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (E.hom.app V)).injective
  change E.hom.app V
      ((modulesSpecToSheaf.obj (tilde I)).obj.map i (tilde.toOpen I (unop U) e)) =
    E.hom.app V sM
  have hres := ConcreteCategory.congr_hom
    (tilde.toOpen_res I (unop U) (unop V) i.unop) e
  change (modulesSpecToSheaf.obj (tilde I)).obj.map i
      (tilde.toOpen I (unop U) e) = tilde.toOpen I (unop V) e at hres
  rw [hres]
  change StructureSheaf.toOpenₗ R I (unop V) e = sStruct
  exact he

end
end Submission.AffineAcyclicity

namespace Submission.AffineAcyclicity

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Abelian
open AlgebraicGeometry PrimeSpectrum

set_option backward.isDefEq.respectTransparency false in
lemma tilde_map_isLocallySurjective
    {R : CommRingCat.{0}} {M N : ModuleCat R} (f : M ⟶ N)
    (hf : Function.Surjective f) :
    TopCat.Presheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map (tilde.map f)).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hx
  let EM := tilde.modulesSpecToSheafIso M
  let EN := tilde.modulesSpecToSheafIso N
  let q : modulesSpecToSheaf.obj (tilde M) ⟶ modulesSpecToSheaf.obj (tilde N) :=
    ⟨EM.hom ≫
      { app U := ModuleCat.ofHom (StructureSheaf.comapₗ f.hom (unop U) (unop U) .rfl) } ≫
        EN.inv⟩
  have hq : tilde.map f = SpecModulesToSheafFullyFaithful.preimage q := rfl
  have hmap : modulesSpecToSheaf.map (tilde.map f) = q := by
    rw [hq]
    exact SpecModulesToSheafFullyFaithful.map_preimage q
  let tN : (structureSheafInType R N).obj.obj (op U) := EN.hom.app (op U) t
  obtain ⟨g, hxg, hgU, n, H⟩ := StructureSheaf.exists_const U tN x hx
  obtain ⟨m, hm⟩ := hf n
  refine ⟨basicOpen g, hgU, ?_, hxg⟩
  let cM : (structureSheafInType R M).obj.obj (op (basicOpen g)) :=
    StructureSheaf.const m g _ le_rfl
  let sM : (modulesSpecToSheaf.obj (tilde M)).obj.obj (op (basicOpen g)) :=
    EM.inv.app (op (basicOpen g)) cM
  refine ⟨sM, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (EN.hom.app (op (basicOpen g)))).injective
  change EN.hom.app (op (basicOpen g))
      (((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map
        (tilde.map f)).hom.app (op (basicOpen g)) sM) =
    EN.hom.app (op (basicOpen g))
      ((tilde N).presheaf.map hgU.hom.op t)
  have hleft : EN.hom.app (op (basicOpen g))
      (((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map
        (tilde.map f)).hom.app (op (basicOpen g)) sM) =
      StructureSheaf.const (f m) g _ le_rfl := by
    change EN.hom.app (op (basicOpen g))
        ((modulesSpecToSheaf.map (tilde.map f)).hom.app (op (basicOpen g)) sM) = _
    rw [hmap]
    dsimp [q, sM]
    have hEM : EM.hom.app (op (basicOpen g))
        (EM.inv.app (op (basicOpen g)) cM) = cM :=
      ConcreteCategory.congr_hom (EM.inv_hom_id_app (op (basicOpen g))) cM
    rw [hEM]
    dsimp [cM]
    have hcomap :
        StructureSheaf.comapₗ f.hom (basicOpen g) (basicOpen g) .rfl
            (StructureSheaf.const m g _ le_rfl) =
          StructureSheaf.const (f m) g _ le_rfl := by
      simpa using StructureSheaf.comapₗ_const f.hom (basicOpen g) (basicOpen g)
        .rfl m g le_rfl
    have hEN (z : (structureSheafInType R N).obj.obj (op (basicOpen g))) :
        EN.hom.app (op (basicOpen g)) (EN.inv.app (op (basicOpen g)) z) = z :=
      ConcreteCategory.congr_hom (EN.inv_hom_id_app (op (basicOpen g))) z
    exact (congrArg (fun z => EN.hom.app (op (basicOpen g))
      (EN.inv.app (op (basicOpen g)) z)) hcomap).trans (hEN _)
  rw [hleft, hm]
  have hnat := EN.hom.naturality hgU.hom.op
  have hnat' := ConcreteCategory.congr_hom hnat t
  change EN.hom.app (op (basicOpen g)) ((tilde N).presheaf.map hgU.hom.op t) =
    (structurePresheafInModuleCat R N).map hgU.hom.op (EN.hom.app (op U) t) at hnat'
  rw [hnat']
  exact H

theorem tilde_map_epi_of_epi {R : CommRingCat.{0}} {M N : ModuleCat R}
    (f : M ⟶ N) [Epi f] :
    Epi ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).map (tilde.map f)) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  exact tilde_map_isLocallySurjective f
    ((ModuleCat.epi_iff_surjective f).mp inferInstance)

end

end Submission.AffineAcyclicity
