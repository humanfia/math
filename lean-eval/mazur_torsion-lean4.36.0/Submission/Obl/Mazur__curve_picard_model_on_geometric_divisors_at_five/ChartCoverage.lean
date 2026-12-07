import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TranslatedCharts
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SmallAtlas
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GeometricSampling
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OpenChart
open AlgebraicGeometry CategoryTheory Limits Opposite TotalPresheaf MonoidalCategory CartesianMonoidalCategory
open GeometricSampling
universe u
noncomputable section
variable {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
theorem locus_map (H : OpenChart F) {T W : Over S} (f : W ⟶ T) (a : F.obj (op T)) :
    H.locus (F.map f.op a) = f.left ⁻¹ᵁ H.locus a := by
  change H.locusOf (element F W _) = _
  rw [← restrict_element,locusOf_restrict]
  rfl
theorem affine_fiber_chart {K : Type u} [Field K] {t : Spec (.of K) ⟶ S}
    (H : OpenChart F) [Smooth H.space.hom] (w : Over.mk t ⟶ H.space) :
    ∃ P : OpenChart F, IsAffine P.space.left ∧ Smooth P.space.hom ∧ Nonempty (Over.mk t ⟶ P.space) := by
  obtain ⟨U,ha,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (show w.left (IsLocalRing.closedPoint K) ∈ (⊤ : H.space.left.Opens) from trivial)
  have inc : Set.range w.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    change Spec (.of K) at y
    exact (Subsingleton.elim y (IsLocalRing.closedPoint K)) ▸ hx
  let k := IsOpenImmersion.lift U.ι w.left inc
  have e : k ≫ U.ι = w.left := IsOpenImmersion.lift_fac ..
  exact ⟨H.subchart U,ha,inferInstanceAs (Smooth (U.ι ≫ H.space.hom)),
    ⟨Over.homMk k (by change k ≫ U.ι ≫ H.space.hom = t; rw [← Category.assoc,e]; exact w.w)⟩⟩
theorem group_pull_comp {T V W : Over S} (f : T ⟶ V) (g : V ⟶ W) (a : G.obj (op W)) :
    G.map f.op (G.map g.op a) = G.map (f ≫ g).op a :=
  congr($(G.map_comp g.op f.op) a).symm
variable (G) {K : Type u} [Field K] {t : Spec (.of K) ⟶ S} (v : G.obj (op (Over.mk t)))
    (H : OpenChart (underlying G)) {V : Over S} (β : G.obj (op V))
def parameterLocus : (pullback V.hom t).Opens :=
  H.locus (T := V ⊗ Over.mk t) (productAt G _ (G.map (snd V (Over.mk t)).op v)
    (G.map (fst V (Over.mk t)).op β))
theorem parameter_mem (x : Over.mk t ⟶ V) (p : Spec (.of K)) :
    fiberLift x p ∈ parameterLocus G v H β ↔
      p ∈ H.locus (productAt G _ v (G.map x.op β)) := by
  let T := Over.mk t
  let y : T ⟶ V ⊗ T := lift x (𝟙 T)
  have comp (a : G.obj (op T)) : G.map (𝟙 T).op a = a := congr($(G.map_id (op T)) a)
  have eq : G.map y.op (productAt G _ (G.map (snd V T).op v) (G.map (fst V T).op β)) =
      productAt G T v (G.map x.op β) := by
    rw [productAt,map_mul,group_pull_comp,group_pull_comp,show y ≫ fst V T = x from lift_fst ..,
      show y ≫ snd V T = 𝟙 _ from lift_snd ..,comp]
  change p ∈ y.left ⁻¹ᵁ H.locus _ ↔ _
  rw [← locus_map]
  change p ∈ H.locus (G.map y.op _) ↔ _
  rw [eq]
variable [IsAlgClosed K] [PreconnectedSpace S] [IsAffine S]
    [IsAffine H.space.left] [Smooth H.space.hom]
theorem cover_by_translation (d : ∀ n, GaloisSheaf (underlying G) (Equiv.Perm (Fin n)))
    (samples : Samples V) (x : Over.mk t ⟶ V)
    (hx : IsLocalRing.closedPoint K ∈ H.locus (productAt G _ v (G.map x.op β))) :
    ∃ P : OpenChart (underlying G), IsAffine P.space.left ∧ Smooth P.space.hom ∧
      ∃ f : Spec (.of K) ⟶ P.space.left, restrict (underlying G) f P.universal = element _ (Over.mk t) v := by
  let U := parameterLocus G v H β
  have non : U.1.Nonempty := ⟨_,(parameter_mem G v H β x _).mpr hx⟩
  obtain ⟨E,fin,et,sur,j,hj⟩ := samples (fun _ : Unit => K) (fun _ => t) (fun _ => U) (fun _ => non)
  have : Nonempty S := ⟨t (IsLocalRing.closedPoint K)⟩
  obtain ⟨n,Q,A,aff,torsor,⟨r⟩⟩ := OrderedSheets.exists_dominating_torsor E
  have := torsor.finite
  have := torsor.surjective
  obtain ⟨b⟩ := OrderedSheets.point_of_surjective Q t
  let μ := G.map (r ≫ j).op β
  let P := translatedBaseChart G Q H μ
  have : IsAffine P.space.left := translated_affine G Q H μ
  have : Smooth P.space.hom := translated_smooth G Q H μ
  let a := liftAt G Q b v
  have ha (g) : IsLocalRing.closedPoint K ∈ P.locusOf (twist A g a) := by
    let k : Over.mk t ⟶ Q := Over.homMk (b.left ≫ A.hom g) (by rw [Category.assoc,A.over,b.w])
    have e : twist A g a = liftAt G Q k v := ext_over _ _ rfl (by
      rw [forget_twist]; exact (forget_liftAt G Q b v).trans (forget_liftAt G Q k v).symm)
    rw [e,translated_locus_lift]
    change IsLocalRing.closedPoint K ∈ H.locus (productAt G _ v (G.map k.op (G.map (r ≫ j).op β)))
    rw [group_pull_comp,← Category.assoc]
    exact (parameter_mem G v H β ((k ≫ r) ≫ j) _).mp (hj () (k ≫ r))
  have ea : forgetBase (underlying G) Q.hom a = element _ (Over.mk t) v := forget_liftAt ..
  simpa only [ea] using P.affine_chart_of_conjugates A torsor (d n) a ha
end
end OpenChart
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
