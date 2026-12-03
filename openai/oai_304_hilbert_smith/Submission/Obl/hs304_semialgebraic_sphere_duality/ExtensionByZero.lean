import Submission.Obl.hs304_semialgebraic_sphere_duality.CoefficientSheaves

/-!
Extension by zero recognized on sections. A real sheaf `H` which is
identified with the constant sheaf over an open set `I` and has zero stalks
off `I` sits in an actual short exact sequence
`0 ⟶ H ⟶ LC X ⟶ i_* LC (Iᶜ) ⟶ 0`, whose second map is restriction of
locally constant functions to the closed complement.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CoefficientSheaf

noncomputable section

variable {X : TopCat.{0}}

/-- A sheaf which is identified with the constant sheaf over an open set `I`
and has zero stalks off `I`. -/
structure InteriorIdentification (X : TopCat.{0}) (I : Opens X) (H : RealSheaf X) where
  iso : (Over.forget I).op ⋙ H.obj ≅ (Over.forget I).op ⋙ (LC X).obj
  boundary : ∀ x : X, x ∉ I → IsZero (sheafStalk X H x)

variable {I : Opens X} {H : RealSheaf X} (D : InteriorIdentification X I H)

namespace InteriorIdentification

/-- The given identification of sections over an open subset of `I`. -/
def sec {W : Opens X} (hW : W ≤ I) : H.obj.obj (op W) ⟶ (LC X).obj.obj (op W) :=
  (D.iso.app (op (Over.mk (homOfLE hW)))).hom

def secInv {W : Opens X} (hW : W ≤ I) : (LC X).obj.obj (op W) ⟶ H.obj.obj (op W) :=
  (D.iso.app (op (Over.mk (homOfLE hW)))).inv

lemma sec_secInv {W : Opens X} (hW : W ≤ I) (g : (LC X).obj.obj (op W)) :
    D.sec hW (D.secInv hW g) = g := by
  have := (D.iso.app (op (Over.mk (homOfLE hW)))).inv_hom_id
  exact congrArg (fun f => f g) (congrArg (fun f => ConcreteCategory.hom f) this)

lemma secInv_sec {W : Opens X} (hW : W ≤ I) (t : H.obj.obj (op W)) :
    D.secInv hW (D.sec hW t) = t := by
  have := (D.iso.app (op (Over.mk (homOfLE hW)))).hom_inv_id
  exact congrArg (fun f => f t) (congrArg (fun f => ConcreteCategory.hom f) this)

lemma sec_injective {W : Opens X} (hW : W ≤ I) : Function.Injective (D.sec hW) := by
  intro a b hab
  rw [← D.secInv_sec hW a, ← D.secInv_sec hW b, hab]

lemma sec_naturality {V W : Opens X} (hVW : V ≤ W) (hW : W ≤ I) (t : H.obj.obj (op W)) :
    D.sec (hVW.trans hW) (H.obj.map (homOfLE hVW).op t) =
      (LC X).obj.map (homOfLE hVW).op (D.sec hW t) := by
  have h := D.iso.hom.naturality
    (Over.homMk (homOfLE hVW) : Over.mk (homOfLE (hVW.trans hW)) ⟶ Over.mk (homOfLE hW)).op
  exact congrArg (fun f => f t) (congrArg (fun f => ConcreteCategory.hom f) h)

open Classical in
/-- Extension by zero of the identified interior sections. -/
def extendFun {W : Opens X} (t : H.obj.obj (op W)) (x : W) : ℝ :=
  if hx : x.1 ∈ I then
    toLC (D.sec (inf_le_right : W ⊓ I ≤ I) (H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t))
      ⟨x.1, x.2, hx⟩
  else 0

lemma extendFun_of_mem {W : Opens X} (t : H.obj.obj (op W)) (x : W) (hx : x.1 ∈ I) :
    D.extendFun t x = toLC (D.sec (inf_le_right : W ⊓ I ≤ I)
      (H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t)) ⟨x.1, x.2, hx⟩ := by
  simp [extendFun, hx]

lemma extendFun_of_not_mem {W : Opens X} (t : H.obj.obj (op W)) (x : W) (hx : x.1 ∉ I) :
    D.extendFun t x = 0 := by
  simp [extendFun, hx]

lemma extendFun_isLocallyConstant {W : Opens X} (t : H.obj.obj (op W)) :
    IsLocallyConstant (D.extendFun t) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  by_cases hx : x.1 ∈ I
  · let g := toLC (D.sec (inf_le_right : W ⊓ I ≤ I)
      (H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t))
    obtain ⟨O, hO, hxO, hconst⟩ :=
      (IsLocallyConstant.iff_exists_open g).mp g.isLocallyConstant ⟨x.1, x.2, hx⟩
    let O' : Set X := Subtype.val '' O
    have hO' : IsOpen O' := (W ⊓ I).isOpen.isOpenMap_subtype_val O hO
    refine ⟨(Subtype.val : W → X) ⁻¹' O', hO'.preimage continuous_subtype_val,
      ⟨⟨x.1, x.2, hx⟩, hxO, rfl⟩, ?_⟩
    rintro y ⟨z, hzO, hzy⟩
    have hyI : y.1 ∈ I := hzy ▸ z.2.2
    rw [D.extendFun_of_mem t y hyI, D.extendFun_of_mem t x hx]
    have hz : (⟨y.1, y.2, hyI⟩ : ↥(W ⊓ I)) = z := Subtype.ext hzy.symm
    rw [hz]
    exact hconst z hzO
  · obtain ⟨V, hxV, hVW, hV0⟩ := exists_res_eq_zero_of_isZero_stalk H t x.1 x.2 (D.boundary x.1 hx)
    refine ⟨(Subtype.val : W → X) ⁻¹' V, V.isOpen.preimage continuous_subtype_val, hxV, ?_⟩
    intro y hyV
    rw [D.extendFun_of_not_mem t x hx]
    by_cases hy : y.1 ∈ I
    · rw [D.extendFun_of_mem t y hy]
      have hVI : V ⊓ I ≤ W ⊓ I := inf_le_inf_right I hVW
      have hnat := D.sec_naturality hVI (inf_le_right : W ⊓ I ≤ I)
        (H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t)
      have hzero : H.obj.map (homOfLE hVI).op
          (H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t) = 0 := by
        rw [res_res, ← res_res H hVW (inf_le_left : V ⊓ I ≤ V) t, hV0, map_zero]
      rw [hzero, map_zero] at hnat
      have := congrArg (fun g : (LC X).obj.obj (op (V ⊓ I)) => toLC g ⟨y.1, hyV, hy⟩) hnat
      exact this.symm
    · exact D.extendFun_of_not_mem t y hy

/-- The extended section, as a locally constant function on all of `W`. -/
def extendSection {W : Opens X} (t : H.obj.obj (op W)) : (LC X).obj.obj (op W) :=
  (⟨D.extendFun t, D.extendFun_isLocallyConstant t⟩ : LocallyConstant W ℝ)

lemma extendSection_apply {W : Opens X} (t : H.obj.obj (op W)) (x : W) :
    toLC (D.extendSection t) x = D.extendFun t x := rfl

lemma extendFun_add {W : Opens X} (t t' : H.obj.obj (op W)) (x : W) :
    D.extendFun (t + t') x = D.extendFun t x + D.extendFun t' x := by
  by_cases hx : x.1 ∈ I
  · simp only [D.extendFun_of_mem _ x hx, map_add]
    rfl
  · simp only [D.extendFun_of_not_mem _ x hx, add_zero]

lemma extendFun_smul {W : Opens X} (r : ℝ) (t : H.obj.obj (op W)) (x : W) :
    D.extendFun (r • t) x = r * D.extendFun t x := by
  by_cases hx : x.1 ∈ I
  · simp only [D.extendFun_of_mem _ x hx, map_smul]
    rfl
  · simp only [D.extendFun_of_not_mem _ x hx, mul_zero]

/-- The extension-by-zero map on sections over `W`. -/
def extendLinear (W : Opens X) : H.obj.obj (op W) →ₗ[ℝ] (LC X).obj.obj (op W) where
  toFun := D.extendSection
  map_add' t t' := LocallyConstant.ext fun x => D.extendFun_add t t' x
  map_smul' r t := LocallyConstant.ext fun x => D.extendFun_smul r t x

lemma extendFun_res {V W : Opens X} (h : V ≤ W) (t : H.obj.obj (op W)) (y : V) :
    D.extendFun (H.obj.map (homOfLE h).op t) y = D.extendFun t ⟨y.1, h y.2⟩ := by
  by_cases hy : y.1 ∈ I
  · rw [D.extendFun_of_mem _ y hy, D.extendFun_of_mem _ ⟨y.1, h y.2⟩ hy]
    have hVI : V ⊓ I ≤ W ⊓ I := inf_le_inf_right I h
    have hnat := D.sec_naturality hVI (inf_le_right : W ⊓ I ≤ I)
      (H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t)
    rw [res_res] at hnat
    rw [res_res]
    exact congrArg (fun g : (LC X).obj.obj (op (V ⊓ I)) => toLC g ⟨y.1, y.2, hy⟩) hnat
  · rw [D.extendFun_of_not_mem _ y hy, D.extendFun_of_not_mem _ ⟨y.1, h y.2⟩ hy]

/-- Extension by zero, as an actual morphism of sheaves. -/
def extend : H ⟶ LC X where
  hom := {
    app W := ModuleCat.ofHom (D.extendLinear W.unop)
    naturality := by
      intro W V i
      ext t
      apply LocallyConstant.ext
      intro y
      exact D.extendFun_res (leOfHom i.unop) t y }

lemma extend_app_apply {W : Opens X} (t : H.obj.obj (op W)) (x : W) :
    toLC ((D.extend.hom.app (op W)) t) x = D.extendFun t x := rfl

lemma extend_injective (W : Opens X) : Function.Injective (D.extend.hom.app (op W)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  apply TopCat.Presheaf.section_ext H W t 0
  intro x hx
  by_cases hxI : x ∈ I
  · have hres : H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t = 0 := by
      apply D.sec_injective (inf_le_right : W ⊓ I ≤ I)
      rw [map_zero]
      apply LocallyConstant.ext
      intro z
      have := congrArg (fun g : (LC X).obj.obj (op W) => toLC g ⟨z.1, z.2.1⟩) ht
      simp only [extend_app_apply, D.extendFun_of_mem t ⟨z.1, z.2.1⟩ z.2.2] at this
      exact this
    rw [← TopCat.Presheaf.germ_res_apply H.presheaf (homOfLE (inf_le_left : W ⊓ I ≤ W)) x
      ⟨hx, hxI⟩ t, hres, map_zero, map_zero]
  · have hs := ModuleCat.subsingleton_of_isZero (D.boundary x hxI)
    exact @Subsingleton.elim _ hs _ _

lemma extend_comp_restriction :
    D.extend ≫ ambientCoefficientRestriction ((I : Set X)ᶜ) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  ext t
  apply LocallyConstant.ext
  intro z
  exact D.extendFun_of_not_mem t ⟨z.1.1, z.2⟩ z.1.2

lemma exists_extend_eq {W : Opens X} (g : (LC X).obj.obj (op W))
    (hg : ∀ x : W, x.1 ∉ I → toLC g x = 0) :
    ∃ t : H.obj.obj (op W), D.extend.hom.app (op W) t = g := by
  let WI : Opens X := W ⊓ I
  let gI : (LC X).obj.obj (op WI) := (LC X).obj.map (homOfLE (inf_le_left : WI ≤ W)).op g
  let t₁ : H.obj.obj (op WI) := D.secInv (inf_le_right : WI ≤ I) gI
  let Vset : Set X := Subtype.val '' {x : W | toLC g x = 0}
  have hVopen : IsOpen Vset :=
    W.isOpen.isOpenMap_subtype_val _ ((toLC g).isLocallyConstant.isOpen_fiber 0)
  let V : Opens X := ⟨Vset, hVopen⟩
  have hVW : V ≤ W := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hcompat : ∀ (O : Opens X) (hOI : O ≤ WI) (hOV : O ≤ V),
      H.obj.map (homOfLE hOI).op t₁ = 0 := by
    intro O hOI hOV
    apply D.sec_injective (hOI.trans (inf_le_right : WI ≤ I))
    rw [map_zero, D.sec_naturality hOI (inf_le_right : WI ≤ I), D.sec_secInv]
    apply LocallyConstant.ext
    intro y
    obtain ⟨x, hx0, hxy⟩ := hOV y.2
    change toLC g ⟨y.1, _⟩ = 0
    have : (⟨y.1, (hOI.trans inf_le_left) y.2⟩ : W) = x := Subtype.ext hxy.symm
    rw [this]
    exact hx0
  let U : Bool → Opens X := fun b => cond b WI V
  let sf : ∀ b : Bool, H.obj.obj (op (U b)) := fun b =>
    Bool.rec (motive := fun b => H.obj.obj (op (U b))) 0 t₁ b
  have hsf : TopCat.Presheaf.IsCompatible H.obj U sf := by
    intro i j
    cases i <;> cases j
    · change H.obj.map _ 0 = H.obj.map _ 0
      rw [map_zero, map_zero]
    · change H.obj.map _ 0 = H.obj.map _ t₁
      rw [map_zero]
      exact (hcompat (V ⊓ WI) inf_le_right inf_le_left).symm
    · change H.obj.map _ t₁ = H.obj.map _ 0
      rw [map_zero]
      exact hcompat (WI ⊓ V) inf_le_left inf_le_right
    · rfl
  have hcover : W ≤ iSup U := by
    intro x hx
    rw [Opens.mem_iSup]
    by_cases hxI : x ∈ I
    · exact ⟨true, hx, hxI⟩
    · exact ⟨false, ⟨x, hx⟩, hg ⟨x, hx⟩ hxI, rfl⟩
  have hUW : ∀ b, U b ≤ W := by
    intro b
    cases b
    · exact hVW
    · exact inf_le_left
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' H U W (fun b => homOfLE (hUW b))
    hcover sf hsf
  refine ⟨t, ?_⟩
  apply LocallyConstant.ext
  intro x
  change D.extendFun t x = toLC g x
  by_cases hxI : x.1 ∈ I
  · rw [D.extendFun_of_mem t x hxI]
    have h1 : H.obj.map (homOfLE (inf_le_left : W ⊓ I ≤ W)).op t = t₁ := ht true
    rw [h1, D.sec_secInv]
    rfl
  · rw [D.extendFun_of_not_mem t x hxI, hg x hxI]

/-- The extension-by-zero short complex. -/
def shortComplex : ShortComplex (RealSheaf X) :=
  ShortComplex.mk D.extend (ambientCoefficientRestriction ((I : Set X)ᶜ)) D.extend_comp_restriction

theorem shortExact : D.shortComplex.ShortExact := by
  obtain ⟨hex, hmono⟩ := sheaf_exact_and_mono_of_sections D.shortComplex
    (by
      intro W
      intro g
      constructor
      · intro hg
        obtain ⟨t, ht⟩ := D.exists_extend_eq (W := W.unop) g (by
          intro x hx
          have := congrArg (fun f : (subsetCoefficientSheaf ((I : Set X)ᶜ)).obj.obj (op W.unop) =>
            toSubLC f ⟨⟨x.1, hx⟩, x.2⟩) hg
          exact this)
        exact ⟨t, ht⟩
      · rintro ⟨t, rfl⟩
        have := congrArg (fun f => (f.hom.app W) t) D.extend_comp_restriction
        exact this)
    (fun W => D.extend_injective W.unop)
  have hepi : Epi D.shortComplex.g :=
    ambientCoefficientRestriction_epi ((I : Set X)ᶜ) I.isOpen.isClosed_compl
  exact ⟨hex⟩

end InteriorIdentification

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
