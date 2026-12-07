import Submission.Lib.EisensteinWeakDescent.AdicCongruence
namespace Submission.Lib.EisensteinWeakDescent.AdicGroup
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open AdicCongruence
universe u
variable {R : CommRingCat.{u}}
noncomputable section
/-- Restriction of group sections along an arbitrary test morphism. -/
def restrict {S : Scheme.{u}} (r : S ⟶ Spec R) (G : Over (Spec R)) [MonObj G] :
    (𝟙_ (Over (Spec R)) ⟶ G) →* (Over.mk r ⟶ G) where
  toFun s := toUnit (Over.mk r) ≫ s
  map_one' := comp_one _
  map_mul' _ _ := comp_mul ..
/-- The congruence subgroup of sections trivial modulo the indicated positive power. -/
def depth (t : R) (G : Over (Spec R)) [GrpObj G] (n : ℕ) :
    Subgroup (𝟙_ (Over (Spec R)) ⟶ G) :=
  (restrict (thickening t (n+1)) G).ker
theorem mem_depth_iff (t : R) (G : Over (Spec R)) [GrpObj G] (n : ℕ)
    (s : 𝟙_ (Over (Spec R)) ⟶ G) :
    s ∈ depth t G n ↔ thickening t (n+1) ≫ s.left = thickening t (n+1) ≫ η[G].left := by
  change (toUnit (Over.mk (thickening t (n+1))) ≫ s = 1) ↔ _
  constructor
  · intro h
    exact congrArg (fun v : Over.mk (thickening t (n+1)) ⟶ G => v.left) h
  · intro h
    exact Over.OverMorphism.ext h
theorem separated_depth [IsLocalRing R] [IsNoetherianRing R] (t : R) (ht : t ∈ maximalIdeal R)
    (G : Over (Spec R)) [GrpObj G] : ⨅ n, depth t G n = ⊥ := by
  apply bot_unique
  intro s hs
  rw [Subgroup.mem_bot]
  apply Over.OverMorphism.ext
  apply section_eq_of_congruences t ht
  exact fun n => (mem_depth_iff t G n s).mp (Subgroup.mem_iInf.mp hs n)
private theorem all_tests {p : ℕ} (G : Over (Spec R)) [MonObj G] (s : 𝟙_ (Over (Spec R)) ⟶ G)
    (hs : thickening (p:R) 1 ≫ s.left = thickening (p:R) 1 ≫ η[G].left)
    (S : CommRingCat.{u}) (hp : (p:S) = 0) (a : Spec S ⟶ G.left) :
    a ≫ G.hom ≫ s.left = a ≫ G.hom ≫ η[G].left := by
  obtain ⟨f,hf⟩ := Spec.map_surjective (a ≫ G.hom)
  let I := Ideal.span ({(p:R)^1} : Set R)
  have hI : I ≤ RingHom.ker f.hom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change f.hom ((p:R)^1) = 0
    simp only [pow_one,map_natCast,hp]
  let b := Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I f.hom hI))
  have h : b ≫ thickening (p:R) 1 = a ≫ G.hom := by
    rw [← hf,thickening,← Spec.map_comp]
    rfl
  rw [← Category.assoc, ← h, Category.assoc,hs,← Category.assoc,h,Category.assoc]
/-- Sections trivial modulo p have p^n-th power trivial modulo p^(n+1);
this also holds for p=2 and for non-smooth group schemes. -/
theorem pow_mem_depth [IsLocalRing R] (p : ℕ) (hp : (p:R) ∈ maximalIdeal R)
    (G : Over (Spec R)) [GrpObj G] (n : ℕ) (s : 𝟙_ (Over (Spec R)) ⟶ G)
    (hs : s ∈ depth (p:R) G 0) : s^(p^n) ∈ depth (p:R) G n := by
  let T : End G := .of ((𝟙 G : G ⟶ G) * (toUnit G ≫ s))
  have translate {A : Over (Spec R)} (a : A ⟶ G) :
      a ≫ T.asHom = a * (toUnit A ≫ s) := by
    change a ≫ ((𝟙 G : G ⟶ G) * (toUnit G ≫ s)) = _
    rw [comp_mul, Category.comp_id, comp_toUnit_assoc]
  have iterate (k : ℕ) {A : Over (Spec R)} (a : A ⟶ G) :
      a ≫ (T^k).asHom = a * (toUnit A ≫ s^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',End.mul_asHom,← Category.assoc,translate,ih,pow_succ,comp_mul,_root_.mul_assoc]
  let t : End G.left := (Over.forget (Spec R)).mapEnd G T
  have hred (S : CommRingCat.{u}) (hpS : (p:S) = 0) (a : Spec S ⟶ G.left) : a ≫ t.asHom = a := by
    let A := Over.mk (a ≫ G.hom)
    let j : A ⟶ G := Over.homMk a rfl
    have he : toUnit A ≫ s = toUnit A ≫ η[G] := by
      apply Over.OverMorphism.ext
      exact (Category.assoc ..).trans ((all_tests G s ((mem_depth_iff _ G 0 s).mp hs) S hpS a).trans (Category.assoc ..).symm)
    have hh : j ≫ T.asHom = j := by rw [translate,he,one_eq_one,comp_one,_root_.mul_one]
    exact congrArg Over.Hom.left hh
  have h := end_pow_congruence t p hred hp η[G].left n
  rw [mem_depth_iff]
  have he : η[G].left ≫ (t^(p^n)).asHom = (s^(p^n)).left := by
    have e : η[G] ≫ (T^(p^n)).asHom = s^(p^n) := by simp [iterate,one_eq_one]
    dsimp only [t]
    rw [← map_pow]
    exact congrArg (fun v : 𝟙_ (Over (Spec R)) ⟶ G => v.left) e
  rwa [he] at h
end
end Submission.Lib.EisensteinWeakDescent.AdicGroup
