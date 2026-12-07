import Submission.Obl.Mazur__hecke_translate_unramified_stalk.Verschiebung
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusQuotient
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.QuotientComparison
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Smooth
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelianSchemeTorsion Submission.Lib.AbelianTorsionPoints
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Scheme.{u}}
abbrev power (J : AbelianScheme S) (n : ℕ) : J.group.X ⟶ J.group.X := (𝟙 J.group.X) ^ n
/-- A homomorphism trivial on n-torsion factors through multiplication by n
when that multiplication map is an fpqc cover. -/
theorem desc_power {J : AbelianScheme S} {G : Over S} [GrpObj G] (n : ℕ)
    [EffectiveEpi (power J n).left] (t : J.group.X ⟶ G) [IsMonHom t]
    (ht : torsionInclusion J n ≫ t = 1) : ∃ g, power J n ≫ g = t := by
  have := J.commutative
  apply Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.desc_of_kernel_pairs
  intro W x y h
  have hn : (x/y)^n = 1 := by
    rw [div_pow, div_eq_one]
    simpa only [power, comp_pow, Category.comp_id] using h
  let a := (torsionPointsEquiv J n W).symm ⟨x/y, hn⟩
  have ha : a ≫ torsionInclusion J n = x/y :=
    congrArg Subtype.val ((torsionPointsEquiv J n W).apply_symm_apply _)
  apply div_eq_one.mp
  rw [← GrpObj.div_comp, ← ha, Category.assoc, ht, comp_one]
/-- The division torsor over the source of a map to an abelian scheme. -/
abbrev division {C : Over S} (J : AbelianScheme S) (a : C ⟶ J.group.X) (n : ℕ) :=
  pullback a (power J n)
/-- Translation on the division torsor by a possibly infinitesimal torsion point. -/
def translate {C T : Over S} (J : AbelianScheme S) (a : C ⟶ J.group.X) (n : ℕ)
    (x : T ⟶ division J a n) (z : T ⟶ (subgroup n J).X) : T ⟶ division J a n := by
  let := J.commutative
  refine pullback.lift (x ≫ pullback.fst _ _) ((x ≫ pullback.snd _ _) * (z ≫ torsionInclusion J n)) ?_
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  simp only [power, comp_pow, Category.comp_id, mul_pow]
  rw [← comp_pow (torsionInclusion J n), torsionInclusion_pow, comp_one, _root_.mul_one]
/-- A finite group scheme to which a nontrivial homomorphic image of the torsion
acts by translation on a map from the division torsor. -/
structure Witness {C : Over S} (J : AbelianScheme S) (a : C ⟶ J.group.X) (n : ℕ) where
  target : Grp (Over S)
  commutative : IsCommMonObj target.X
  finite : IsFinite target.X.hom
  φ : subgroup n J ⟶ target
  nontrivial : φ.hom.hom ≠ 1
  r : division J a n ⟶ target.X
  equivariant : ∀ {T : Over S} (x : T ⟶ division J a n) (z : T ⟶ (subgroup n J).X),
    translate J a n x z ≫ r = (x ≫ r) * (z ≫ φ.hom.hom)
private theorem kernel_point {A B : Grp (Over S)} [IsCommMonObj B.X] (f : A ⟶ B) {T : Over S} (x : T ⟶ A.X)
    (hx : x ≫ f.hom.hom = 1) :
    ∃ y : T ⟶ (equalizer f 1).X, y ≫ (equalizer.ι f 1).hom.hom = x := by
  let U := Grp.forget (Over S)
  let L := isLimitOfHasEqualizerOfPreservesLimit U f 1
  have h : x ≫ U.map f = x ≫ U.map (1 : A ⟶ B) := hx.trans (comp_one x).symm
  exact ⟨L.lift (Fork.ofι x h), L.fac _ WalkingParallelPair.zero⟩
private theorem finite_kernel {A B : Grp (Over S)} [IsCommMonObj B.X] (f : A ⟶ B) [IsFinite f.hom.hom.left] :
    IsFinite (equalizer f 1).X.hom := by
  let K := equalizer f 1
  let i := (equalizer.ι f 1).hom.hom
  have : Mono i := (Grp.forget _).map_mono (equalizer.ι f 1)
  have h : IsPullback i (toUnit K.X) f.hom.hom η[B.X] := by
    apply IsPullback.mk'
    · have h := congrArg (fun m : K ⟶ B ↦ m.hom.hom) (equalizer.condition f 1)
      change i ≫ f.hom.hom = i ≫ (1 : A.X ⟶ B.X) at h
      exact h.trans (comp_one i)
    · intro _ _ _ he _
      exact (cancel_mono i).mp he
    · intro T x y he
      have he' : x ≫ f.hom.hom = 1 := by simpa only [one_eq_one, comp_one] using he
      obtain ⟨w,hw⟩ := kernel_point f x he'
      exact ⟨w,hw,toUnit_unique _ _⟩
  exact MorphismProperty.of_isPullback (P := @IsFinite) (h.map (Over.forget S)) ‹IsFinite f.hom.hom.left›
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hk : ∀ x : k, x ^ p = x)
private theorem torsion_restriction_ne_one (J A : AbelianScheme (Spec (.of k)))
    (π : J.group.X ⟶ A.group.X) [IsMonHom π] [Smooth π.left] (d : ℕ)
    [SmoothOfRelativeDimension (d+1) A.group.X.hom] [EffectiveEpi (power J p).left]
    (V : A.group.X ⟶ A.group.X) [IsMonHom V]
    (hV : V ≫ frobeniusOver p hk A.group.X = power A p) :
    torsionInclusion J p ≫ (π ≫ V) ≠ 1 := by
  intro h
  obtain ⟨g,hg⟩ := desc_power p (π ≫ V) h
  have := Over.epi_of_epi_left (power J p)
  have he : g ≫ frobeniusOver p hk A.group.X = π := by
    apply (cancel_epi (power J p)).mp
    rw [← Category.assoc, hg, Category.assoc, hV]
    simp [power, comp_pow, pow_comp]
  exact frobenius_composite_not_smooth p hk g η[J.group.X] d (he ▸ inferInstanceAs (Smooth π.left))
/-- Frobenius on a proper abelian variety is finite: on underlying points it
is the identity, so the proper morphism is quasi-finite. -/
theorem finite_frobenius (A : AbelianScheme (Spec (.of k))) :
    IsFinite (frobeniusOver p hk A.group.X).left := by
  let f := frobeniusOver p hk A.group.X
  have := A.proper
  have : IsProper (f.left ≫ A.group.X.hom) := f.w.symm ▸ A.proper
  have := IsProper.of_comp f.left A.group.X.hom
  have := LocallyQuasiFinite.of_injective (f := f.left) (show Function.Injective id from Function.injective_id)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left
/-- A Frobenius lift of the curve map into a smooth positive-dimensional
quotient trivializes a nontrivial finite quotient of its division torsor. -/
theorem witness_of_frobenius_lift [PerfectField k] {C : Over (Spec (.of k))}
    (J A : AbelianScheme (Spec (.of k))) (a : C ⟶ J.group.X)
    (π : J.group.X ⟶ A.group.X) [IsMonHom π] [Smooth π.left] (d : ℕ)
    [SmoothOfRelativeDimension (d+1) A.group.X.hom] [EffectiveEpi (power J p).left]
    (g : C ⟶ A.group.X) (hg : g ≫ frobeniusOver p hk A.group.X = a ≫ π) :
    Nonempty (Witness J a p) := by
  let := J.commutative
  let := A.commutative
  let F := frobeniusOver p hk A.group.X
  have : IsMonHom F := isMonHom_frobeniusOver p hk A.group.X
  let Fr : A.group ⟶ A.group := Grp.homMk F
  let K := equalizer Fr 1
  let i := (equalizer.ι Fr 1).hom.hom
  have : Mono i := (Grp.forget _).map_mono (equalizer.ι Fr 1)
  have : IsMonHom i := inferInstanceAs (IsMonHom (equalizer.ι Fr 1).hom.hom)
  have hcomm : IsCommMonObj K.X := by
    apply (isCommMonObj_iff_isMulCommutative _).mpr
    intro W
    exact ⟨⟨fun x y ↦ (cancel_mono i).mp (by rw [mul_comp, mul_comp, mul_comm])⟩⟩
  have : IsFinite Fr.hom.hom.left := finite_frobenius p hk A
  obtain ⟨V, hVmon, hV⟩ := exists_verschiebung p hk A
  let v := π ≫ V
  let m := power J p
  have hm : v ≫ F = m ≫ π := by
    rw [show v = π ≫ V from rfl, Category.assoc, hV]
    simp [m, power, pow_comp, comp_pow]
  let t := torsionInclusion J p ≫ v
  have htf : t ≫ F = 1 := by
    change (torsionInclusion J p ≫ v) ≫ F = 1
    rw [Category.assoc, hm, ← Category.assoc]
    simp [m, power, comp_pow, torsionInclusion_pow]
  have : IsMonHom (torsionInclusion J p) := inferInstanceAs
    (IsMonHom (equalizer.ι ((𝟙 J.group : J.group ⟶ _) ^ p) 1).hom.hom)
  let T : subgroup p J ⟶ A.group := Grp.homMk t
  let φ : subgroup p J ⟶ K := equalizer.lift T (by
    apply Grp.hom_ext
    exact htf.trans (comp_one _).symm)
  have hφ : φ.hom.hom ≫ i = t :=
    congrArg (fun f : subgroup p J ⟶ A.group ↦ f.hom.hom) (equalizer.lift_ι T _)
  let l := pullback.fst a m
  let r := pullback.snd a m
  let z := (r ≫ v) / (l ≫ g)
  have hz : z ≫ F = 1 := by
    change ((r ≫ v) / (l ≫ g)) ≫ F = 1
    rw [GrpObj.div_comp, div_eq_one, Category.assoc r v, Category.assoc l g, hm, hg,
      ← Category.assoc r m, ← Category.assoc l a, show r ≫ m = l ≫ a from pullback.condition.symm]
  obtain ⟨w,hw⟩ := kernel_point Fr z hz
  refine ⟨⟨K, hcomm, finite_kernel Fr, φ, ?_, w, ?_⟩⟩
  · intro he
    exact torsion_restriction_ne_one p hk J A π d V hV ((hφ.symm.trans (congrArg (· ≫ i) he)).trans (one_comp i))
  · intro W x u
    apply (cancel_mono i).mp
    rw [Category.assoc, hw, mul_comp, Category.assoc, Category.assoc, hφ, hw]
    change translate J a p x u ≫ ((r ≫ v)/(l ≫ g)) =
      (x ≫ ((r ≫ v)/(l ≫ g))) * (u ≫ torsionInclusion J p ≫ v)
    have h₁ : translate J a p x u ≫ r = (x ≫ r) * (u ≫ torsionInclusion J p) := pullback.lift_snd ..
    have h₂ : translate J a p x u ≫ l = x ≫ l := pullback.lift_fst ..
    rw [GrpObj.comp_div, GrpObj.comp_div, ← Category.assoc (translate ..) r, h₁,
      ← Category.assoc (translate ..) l, h₂, mul_comp, Category.assoc, Category.assoc, Category.assoc]
    exact mul_div_right_comm ..
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk.FrobeniusTorsor
