-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/DoubledGluing.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.GluingDiagrams
import Submission.Obl.hs304_test_witt_localization.Surjectivity.NilpotentCorrection

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-!
The diagonal octahedron glues two symmetric morphisms with the same self-dual
cone. The nonsingular completion initially supplied by TR3 is symmetrized
using the nilpotent correction proved in NilpotentCorrection.
The route follows the informal proposal of x0673/o186 (notes at a089f66);
all proofs here are new.
-/

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasBinaryBiproducts C] [Linear ℚ C]

noncomputable section

/-- Two symmetric morphisms with a common compatible self-dual cone glue to
an honest nonsingular symmetric form after taking their difference. -/
theorem exists_doubled_gluing (D : Duality C) (hD : D.IsExact)
    {N A₁ A₂ : C}
    (n₁ : N ⟶ A₁) (p₁ : A₁ ⟶ D.obj A₁) (v₁ : D.obj A₁ ⟶ N⟦(1 : ℤ)⟧)
    (n₂ : N ⟶ A₂) (p₂ : A₂ ⟶ D.obj A₂) (v₂ : D.obj A₂ ⟶ N⟦(1 : ℤ)⟧)
    (hp₁ : p₁ = (D.eta A₁).hom ≫ D.map p₁)
    (hp₂ : p₂ = (D.eta A₂).hom ≫ D.map p₂)
    (h₁ : Triangle.mk n₁ p₁ v₁ ∈ distTriang C)
    (h₂ : Triangle.mk n₂ p₂ v₂ ∈ distTriang C)
    (χ : N⟦(1 : ℤ)⟧ ≅ D.obj N)
    (hv₁ : v₁ ≫ χ.hom = D.map n₁)
    (hv₂ : v₂ ≫ χ.hom = D.map n₂)
    (hχ : -(shiftFunctor C (1 : ℤ)).map n₁ ≫
        (shiftFunctor C (1 : ℤ)).map (D.eta A₁).hom =
      χ.hom ≫ (D.dualTriangle (Triangle.mk n₁ p₁ v₁)).mor₃) :
    ∃ (B : C) (u : A₁ ⊞ A₂ ⟶ B) (e : B ⟶ N⟦(1 : ℤ)⟧) (b : B ≅ D.obj B),
      Triangle.mk (biprod.lift n₁ n₂) u e ∈ distTriang C ∧
      b.hom = (D.eta B).hom ≫ D.map b.hom ∧
      u ≫ b.hom ≫ D.map u = blockPairing p₁ (-p₂) := by
  letI := D.additive
  let T₁ := Triangle.mk n₁ p₁ v₁
  let T₂ := Triangle.mk n₂ p₂ v₂
  let Tsum := Triangle.mk (biprod.map n₁ n₂) (biprod.map p₁ p₂)
    (biprod.desc (v₁ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inl)
      (v₂ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr))
  let Δ : N ⟶ N ⊞ N := biprod.lift (𝟙 N) (𝟙 N)
  let d : N ⊞ N ⟶ N := biprod.fst - biprod.snd
  let n : N ⟶ A₁ ⊞ A₂ := biprod.lift n₁ n₂
  have hΔ : Triangle.mk Δ d (0 : N ⟶ N⟦(1 : ℤ)⟧) ∈ distTriang C :=
    diagonalTriangle_distinguished N
  have hsum : Tsum ∈ distTriang C := Dense.sumTriangle_distinguished T₁ T₂ h₁ h₂
  have hcomp : Δ ≫ Tsum.mor₁ = n := by
    dsimp only [Tsum, Triangle.mk]
    ext <;> simp [Δ, n]
  obtain ⟨B, u, e, hT⟩ := distinguished_cocone_triangle n
  let T := Triangle.mk n u e
  let o := Triangulated.someOctahedron hcomp hΔ hsum hT
  let E := signedDualBiprodIso D A₁ A₂
  let a : N ⟶ B := o.m₁
  let π : B ⟶ D.obj (A₁ ⊞ A₂) := o.m₃ ≫ E.hom
  let δ : D.obj (A₁ ⊞ A₂) ⟶ N⟦(1 : ℤ)⟧ :=
    E.inv ≫ Tsum.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map d
  let S := Triangle.mk a π δ
  have hS : S ∈ distTriang C := by
    let f : o.triangle ≅ S := Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) E
      (by simp [S, a]) (by simp [S, π])
      (by simp [S, δ, Tsum])
    exact isomorphic_distinguished _ o.mem _ f.symm
  have hδ : δ ≫ χ.hom = D.map n := by
    have hh : Tsum.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map d ≫ χ.hom = E.hom ≫ D.map n := by
      dsimp only [Tsum, Triangle.mk]
      ext <;> simp [d, E, signedDualBiprodIso, Category.assoc,
        ← Functor.map_comp_assoc, -Functor.map_comp, n, ← D.map_comp, hv₁, hv₂]
    dsimp only [δ]
    simp only [Category.assoc]
    rw [hh]
    simp only [Iso.inv_hom_id_assoc]
  obtain ⟨b₀, hb₀, hb₃⟩ := complete_distinguished_triangle_morphism₁
    S.rotate (D.dualTriangle T) (rot_of_distTriang S hS) (hD.1 T hT)
    (𝟙 _) χ.hom (by
      change δ ≫ χ.hom = 𝟙 _ ≫ D.map n
      simpa only [Category.id_comp] using hδ)
  have hbπ : b₀ ≫ D.map u = π := by
    change π ≫ 𝟙 _ = b₀ ≫ D.map u at hb₀
    simpa only [Category.comp_id] using hb₀.symm
  let φ : S.rotate ⟶ D.dualTriangle T :=
    { hom₁ := b₀
      hom₂ := 𝟙 _
      hom₃ := χ.hom
      comm₁ := hb₀
      comm₂ := by
        change δ ≫ χ.hom = 𝟙 _ ≫ D.map n
        simpa only [Category.id_comp] using hδ
      comm₃ := hb₃ }
  haveI : IsIso b₀ := isIso₁_of_isIso₂₃ φ (rot_of_distTriang S hS) (hD.1 T hT)
    (by change IsIso (𝟙 _); infer_instance) (by change IsIso χ.hom; infer_instance)
  let b : B ≅ D.obj B := asIso b₀
  have huf : u ≫ o.m₃ = Tsum.mor₂ := o.comm₃
  have ha₁ : n₁ ≫ (biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ u = a := by
    have hh := congrArg (fun q => (biprod.inl : N ⟶ N ⊞ N) ≫ q) o.comm₁
    simpa [Δ, d, Tsum, a, Category.assoc] using hh.symm
  have hwfst : Tsum.mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map (biprod.fst : N ⊞ N ⟶ N) =
      biprod.fst ≫ v₁ := by
    change biprod.desc (v₁ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inl)
      (v₂ ≫ (shiftFunctor C (1 : ℤ)).map biprod.inr) ≫
      (shiftFunctor C (1 : ℤ)).map biprod.fst = biprod.fst ≫ v₁
    ext <;> simp [Category.assoc, ← Functor.map_comp]
  have hev : e = o.m₃ ≫ biprod.fst ≫ v₁ := by
    have hcomm : e ≫ (shiftFunctor C (1 : ℤ)).map Δ = o.m₃ ≫ Tsum.mor₃ := o.comm₄
    calc
      e = (e ≫ (shiftFunctor C (1 : ℤ)).map Δ) ≫
          (shiftFunctor C (1 : ℤ)).map biprod.fst := by
        simp [Category.assoc, ← Functor.map_comp, Δ]
      _ = (o.m₃ ≫ Tsum.mor₃) ≫ (shiftFunctor C (1 : ℤ)).map biprod.fst := by rw [hcomm]
      _ = _ := by rw [Category.assoc, hwfst]
  have he : b.hom ≫ D.map a = e ≫ χ.hom := by
    rw [← ha₁, D.map_comp, D.map_comp]
    simp only [Category.assoc]
    change b₀ ≫ D.map u ≫ D.map (biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ D.map n₁ = _
    calc
      _ = π ≫ D.map (biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ D.map n₁ := by
        simpa only [Category.assoc] using congrArg (fun z => z ≫
          D.map (biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ D.map n₁) hbπ
      _ = o.m₃ ≫ biprod.fst ≫ D.map n₁ := by
        simp only [π, E, Category.assoc, signedDualBiprodIso_hom_inl_assoc]
      _ = e ≫ χ.hom := by
        simpa only [Category.assoc, hv₁] using congrArg (fun z => z ≫ χ.hom) hev.symm
  let β : T ⟶ T₁ :=
    { hom₁ := 𝟙 N
      hom₂ := biprod.fst
      hom₃ := o.m₃ ≫ biprod.fst
      comm₁ := by simp [T, T₁, n]
      comm₂ := by
        change u ≫ (o.m₃ ≫ biprod.fst) = biprod.fst ≫ p₁
        rw [← Category.assoc, huf]
        simp [Tsum]
      comm₃ := by simpa [T, T₁] using hev }
  let α : T₁ ⟶ S :=
    { hom₁ := 𝟙 N
      hom₂ := (biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ u
      hom₃ := D.map (biprod.fst : A₁ ⊞ A₂ ⟶ A₁)
      comm₁ := by simpa [T₁, S] using ha₁
      comm₂ := by
        change p₁ ≫ D.map biprod.fst = (biprod.inl ≫ u) ≫ π
        dsimp only [π]
        rw [Category.assoc, ← Category.assoc u, huf]
        simp [Tsum, E, signedDualBiprodIso]
      comm₃ := by
        change v₁ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 N) =
          D.map biprod.fst ≫ δ
        simp [δ, E, signedDualBiprodIso, Tsum, d,
          Category.assoc, ← D.map_comp_assoc, -Duality.map_comp, ← Functor.map_comp, Dual.map_zero'] }
  let η : T₁.rotate ⟶ D.dualTriangle T₁ :=
    { hom₁ := (D.eta A₁).hom
      hom₂ := 𝟙 _
      hom₃ := χ.hom
      comm₁ := by
        change p₁ ≫ 𝟙 _ = (D.eta A₁).hom ≫ D.map p₁
        simpa only [Category.comp_id] using hp₁
      comm₂ := by
        change v₁ ≫ χ.hom = 𝟙 _ ≫ D.map n₁
        simpa only [Category.id_comp] using hv₁
      comm₃ := by simpa [T₁, Triangle.rotate, Functor.map_neg] using hχ }
  letI : (parentDuality D).functor.Additive := D.additive
  letI : (parentDuality D).functor.CommShift ℤ := D.commShift
  let f : T₁.rotate ⟶ D.dualTriangle T := (rotate C).map α ≫ φ
  let g : T₁.rotate ⟶ D.dualTriangle T := η ≫ (parentDuality D).dualTriangleFunctor.map β.op
  have hfg : n₁ ≫ ((biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ u ≫ b.hom) =
      n₁ ≫ (D.eta A₁).hom ≫ D.map (o.m₃ ≫ biprod.fst) := by
    apply (shiftFunctor C (1 : ℤ)).map_injective
    have hf₃ : f.hom₃ = χ.hom := by
      change (shiftFunctor C (1 : ℤ)).map (𝟙 N) ≫ χ.hom = χ.hom
      exact (congrArg (fun z => z ≫ χ.hom)
        ((shiftFunctor C (1 : ℤ)).map_id N)).trans (Category.id_comp χ.hom)
    have hg₃ : g.hom₃ = χ.hom := by
      change χ.hom ≫ D.map (𝟙 N) = χ.hom
      simp only [D.map_id, Category.comp_id]
    have hf := f.comm₃
    have hg := g.comm₃
    rw [hf₃] at hf
    rw [hg₃] at hg
    have hh := hf.trans hg.symm
    have hf₁ : f.hom₁ = ((biprod.inl : A₁ ⟶ A₁ ⊞ A₂) ≫ u) ≫ b.hom := rfl
    have hg₁ : g.hom₁ = (D.eta A₁).hom ≫ D.map (o.m₃ ≫ biprod.fst) := rfl
    rw [hf₁, hg₁] at hh
    dsimp only [T₁, Triangle.rotate, Triangle.mk] at hh
    simpa only [Functor.map_comp, Functor.map_neg, Preadditive.neg_comp,
      neg_inj, Category.assoc] using hh
  have hab : a ≫ b.hom = (D.eta N).hom ≫ D.map (e ≫ χ.hom) := by
    rw [← ha₁]
    calc
      _ = n₁ ≫ (D.eta A₁).hom ≫ D.map (o.m₃ ≫ biprod.fst) := by
        simpa only [Category.assoc] using hfg
      _ = (D.eta N).hom ≫ D.map ((o.m₃ ≫ biprod.fst) ≫ D.map n₁) := by
        rw [← Category.assoc n₁, Dual.bidual_naturality]
        simp only [D.map_comp, Category.assoc]
      _ = _ := by
        apply congrArg (fun z => (D.eta N).hom ≫ D.map z)
        rw [← hv₁]
        simpa only [Category.assoc] using congrArg (fun z => z ≫ χ.hom) hev.symm
  have hblock : u ≫ b.hom ≫ D.map u = blockPairing p₁ (-p₂) := by
    change u ≫ b₀ ≫ D.map u = _
    rw [hbπ]
    change u ≫ o.m₃ ≫ E.hom = _
    rw [← Category.assoc, huf]
    simp [Tsum, E, signedDualBiprodIso, blockPairing,
      biprod.map_eq, Category.assoc]
  have hpsym : u ≫ b.hom ≫ D.map u =
      (D.eta (A₁ ⊞ A₂)).hom ≫ D.map (u ≫ b.hom ≫ D.map u) := by
    rw [hblock]
    exact blockPairing_symmetric p₁ (-p₂) hp₁ (by
      rw [Dual.map_neg', Preadditive.comp_neg, ← hp₂])
  have hSb : Triangle.mk a (b.hom ≫ D.map u) δ ∈ distTriang C := by
    change Triangle.mk a (b₀ ≫ D.map u) δ ∈ distTriang C
    rw [hbπ]
    exact hS
  obtain ⟨b', hb', hpb'⟩ := exists_symmetric_surgery_completion (parentDuality D)
    u e n a b χ δ hT hSb hpsym hab he
  exact ⟨B, u, e, b', hT, hb', hpb'.trans hblock⟩

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
