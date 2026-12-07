import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.KummerPoints
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.KummerHilbert90
import Submission.Lib.AbelianTorsionPoints
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.HeckeChartTrace
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {A B : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
variable (h : A ⟶ B) [IsMonHom h]
abbrev rationalMap := IsMonHom.monoidHom h (Over.mk (𝟙 (Spec (.of K))))
abbrev geometricMap (L : Type u) [Field L] [Algebra K L] := IsMonHom.monoidHom h (pointDomain K L)
abbrev powerClass (K : Type u) [Field K] (n : ℕ) :=
  Kˣ ⧸ (powMonoidHom (α := Kˣ) n).range
/-- Scalar extension of a unit to the coefficient field. -/
def extUnit : Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom
private theorem extUnit_injective : Function.Injective (extUnit (K := K) (L := L)) :=
  fun _ _ e ↦ Units.ext ((algebraMap K L).injective (congrArg Units.val e))
private theorem conj_extUnit (g : Gal(L/K)) (u : Kˣ) :
    g • (extUnit u : Lˣ) = extUnit u := Units.ext (g.commutes (u : K))
omit [IsCommMonObj A] [IsCommMonObj B] in
private theorem conj_post (g : Gal(L/K)) (x : pointDomain K L ⟶ A) :
    geometricMap h L (conj g x) = conj g (geometricMap h L x) := Category.assoc (conjugation _ g) x h
omit [IsCommMonObj A] [IsCommMonObj B] in
private theorem ext_post (x : Over.mk (𝟙 (Spec (.of K))) ⟶ A) :
    geometricMap h L (extend L x) = extend L (rationalMap h x) := Category.assoc (extensionMap _ L) x h
omit [IsCommMonObj A] in
private theorem conj_div (g : Gal(L/K)) (x y : pointDomain K L ⟶ A) :
    conj g (x / y) = conj g x / conj g y := GrpObj.comp_div _ _ _
/-- Conjugation on the geometric kernel of the isogeny. -/
def onKernel (g : Gal(L/K)) (x : (geometricMap h L).ker) : (geometricMap h L).ker :=
  ⟨conj g x.val, by
    rw [MonoidHom.mem_ker, conj_post, MonoidHom.mem_ker.mp x.prop]
    exact comp_one _⟩
variable {n : ℕ} (χ : (geometricMap h L).ker ≃* rootsOfUnity n L)
/-- Galois equivariance of a multiplicative identification of the geometric
kernel with the roots of unity. -/
def IsCyclotomic : Prop :=
  ∀ (g : Gal(L/K)) (z : (geometricMap h L).ker), (χ (onKernel h g z)).val = g • (χ z).val
private def diff {x y : pointDomain K L ⟶ A} (e : geometricMap h L x = geometricMap h L y) :
    (geometricMap h L).ker := ⟨x / y, by rw [MonoidHom.mem_ker, map_div, e, div_self']⟩
/-- The ratio of a Galois conjugate of a lift to the lift itself, in the geometric kernel. -/
def delta {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B} {x : pointDomain K L ⟶ A}
    (e : geometricMap h L x = extend L b) (g : Gal(L/K)) : (geometricMap h L).ker :=
  diff h (show geometricMap h L (conj g x) = geometricMap h L x by
    rw [conj_post, e, conj_extend])
omit [IsCommMonObj A] in
private theorem delta_mul {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B} {x : pointDomain K L ⟶ A}
    (e : geometricMap h L x = extend L b) (g t : Gal(L/K)) :
    delta h e (g*t) = onKernel h g (delta h e t) * delta h e g := by
  apply Subtype.ext
  change conj (g*t) x / x = conj g (conj t x / x) * (conj g x / x)
  rw [conj_mul_gal, conj_div]
  exact (div_mul_div_cancel _ _ _).symm
omit [IsCommMonObj A] in
private theorem isCocycle (hc : IsCyclotomic h χ)
    {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B} {x : pointDomain K L ⟶ A}
    (e : geometricMap h L x = extend L b) :
    groupCohomology.IsMulCocycle₁ (fun g ↦ (χ (delta h e g)).val) := by
  intro g t
  dsimp only
  rw [delta_mul, map_mul, Subgroup.coe_mul, hc]
/-- A Kummer representative of a rational point. The witness consists of a
geometric lift and a unit whose Galois differences describe its conjugates. -/
def Represents (b : Over.mk (𝟙 (Spec (.of K))) ⟶ B) (a : Kˣ) : Prop :=
  ∃ (x : pointDomain K L ⟶ A) (e : geometricMap h L x = extend L b)
    (v : Lˣ), v^n = extUnit a ∧ ∀ g : Gal(L/K), g • v / v = (χ (delta h e g)).val
variable [IsGalois K L]
omit [IsCommMonObj A] in
/-- Every rational point which lifts geometrically has a Kummer representative
if the source is locally of finite type and its kernel is cyclotomic. -/
theorem exists_representative [LocallyOfFiniteType A.hom] (hc : IsCyclotomic h χ)
    (b : Over.mk (𝟙 (Spec (.of K))) ⟶ B) (hb : extend L b ∈ (geometricMap h L).range) :
    ∃ a : Kˣ, Represents h χ b a := by
  obtain ⟨x, e⟩ := hb
  let c (g : Gal(L/K)) := (χ (delta h e g)).val
  obtain ⟨E, hE⟩ := exists_finite_restriction x
  obtain ⟨v, hv⟩ := coboundary_of_finite_restriction c (isCocycle h χ hc e) E (by
    intro g t eq
    apply congrArg (fun z : (geometricMap h L).ker ↦ (χ z).val)
    exact Subtype.ext (congrArg (· / x) (hE g t eq)))
  have fixed (g : Gal(L/K)) : g • v^n = v^n := by
    rw [smul_pow', ← div_eq_one, ← div_pow, hv]
    exact (χ (delta h e g)).prop
  obtain ⟨a, ha⟩ := unit_descends (v^n) fixed
  exact ⟨a, x, e, v, ha.symm, hv⟩
omit [IsGalois K L] in
private theorem represents_div {b d : Over.mk (𝟙 (Spec (.of K))) ⟶ B} {a c : Kˣ}
    (r : Represents h χ b a) (s : Represents h χ d c) : Represents h χ (b / d) (a / c) := by
  obtain ⟨x, ex, v, hv, hv'⟩ := r
  obtain ⟨y, ey, w, hw, hw'⟩ := s
  have e : geometricMap h L (x / y) = extend L (b / d) := by
    rw [map_div, ex, ey]
    exact (GrpObj.comp_div _ _ _).symm
  refine ⟨x / y, e, v / w, by rw [div_pow, hv, hw, map_div], fun g ↦ ?_⟩
  have hd : delta h e g = delta h ex g / delta h ey g := by
    apply Subtype.ext
    change conj g (x / y) / (x / y) = conj g x / x / (conj g y / y)
    rw [conj_div, div_div_div_comm]
  rw [hd, map_div, Subgroup.coe_div, smul_div', div_div_div_comm, hv', hw']
private theorem fixed_div {G H : Type*} [Group G] [CommGroup H] [MulDistribMulAction G H]
    (σ : G) (u v : H) (e : σ • u / u = σ • v / v) : σ • (u/v) = u/v := by
  apply div_eq_one.mp
  rw [smul_div', div_div_div_comm, e, div_self']
/-- A representative is an nth power exactly when the point lifts over the
base field. The forward implication corrects a geometric lift by the unique
kernel point with its prescribed root of unity. -/
theorem power_iff_lift (hc : IsCyclotomic h χ)
    {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B} {a : Kˣ} (r : Represents h χ b a) :
    a ∈ (powMonoidHom (α := Kˣ) n).range ↔ b ∈ (rationalMap h).range := by
  obtain ⟨x, ex, v, hv, hv'⟩ := r
  constructor
  · rintro ⟨s, hs⟩
    let z : rootsOfUnity n L := ⟨v / extUnit s, by
      change (v / extUnit s)^n = 1
      rw [div_pow, hv, ← map_pow, show s^n = a from hs, div_self']⟩
    let k := χ.symm z
    have hk : χ k = z := χ.apply_symm_apply z
    have e (g : Gal(L/K)) : delta h ex g = onKernel h g k / k := by
      apply χ.injective
      apply Subtype.ext
      rw [map_div, Subgroup.coe_div, hc, hk, ← hv']
      change g • v / v = g • (v / extUnit s) / (v / extUnit s)
      rw [smul_div', conj_extUnit, div_div_div_cancel_right]
    have fixed (g : Gal(L/K)) : conj g (x / k.val) = x / k.val := by
      have hg : conj g x / x = conj g k.val / k.val := congrArg Subtype.val (e g)
      apply div_eq_one.mp
      rw [conj_div, div_div_div_comm, hg, div_self']
    obtain ⟨y, hy⟩ := exists_of_fixed _ fixed
    refine ⟨y, extend_injective L ?_⟩
    rw [← ext_post, hy, map_div, ex, MonoidHom.mem_ker.mp k.prop, div_one]
  · rintro ⟨s, rfl⟩
    let k := diff h (ex.trans (ext_post h s).symm)
    have e (g : Gal(L/K)) : delta h ex g = onKernel h g k / k := by
      apply Subtype.ext
      change conj g x / x = conj g (x / extend L s) / (x / extend L s)
      rw [conj_div, conj_extend, div_div_div_cancel_right]
    have fixed (g : Gal(L/K)) : g • (v / (χ k).val) = v / (χ k).val := by
      apply fixed_div
      rw [hv', e, map_div, Subgroup.coe_div, hc]
    obtain ⟨s, hs⟩ := unit_descends _ fixed
    refine ⟨s, extUnit_injective (L := L) ?_⟩
    change extUnit (s^n) = (extUnit a : Lˣ)
    rw [map_pow, show extUnit s = _ from hs, div_pow, show (χ k).val^n = 1 from (χ k).prop,
      div_one, hv]
/-- A rational point determines a unique power class, independently of the
choice of lift or of the Hilbert 90 solution. -/
theorem class_unique (hc : IsCyclotomic h χ)
    {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B} {a a' : Kˣ}
    (r : Represents h χ b a) (s : Represents h χ b a') :
    (a : powerClass K n) = a' := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply (power_iff_lift h χ hc (represents_div h χ r s)).mpr
  rw [div_self']
  exact (rationalMap h).range.one_mem
/-- Cyclotomic isogeny descent on rational points. It embeds the cokernel of
a geometrically surjective map into the multiplicative Kummer classes of K
and identifies the image classes by the geometric lift condition. -/
theorem cyclotomic_descent [LocallyOfFiniteType A.hom] (hc : IsCyclotomic h χ)
    (hs : ∀ b : Over.mk (𝟙 (Spec (.of K))) ⟶ B, extend L b ∈ (geometricMap h L).range) :
    ∃ δ : ((Over.mk (𝟙 (Spec (.of K))) ⟶ B) ⧸ (rationalMap h).range) →* powerClass K n,
      Function.Injective δ ∧ ∀ b a, Represents h χ b a →
        δ (QuotientGroup.mk b) = (a : powerClass K n) := by
  classical
  choose rep hr using fun b ↦ exists_representative h χ hc b (hs b)
  let D : (Over.mk (𝟙 (Spec (.of K))) ⟶ B) →* powerClass K n :=
    MonoidHom.ofMapDiv (fun b ↦ QuotientGroup.mk' _ (rep b)) (fun b c ↦ by
      exact (class_unique h χ hc (hr _) (represents_div h χ (hr b) (hr c))).trans
        (map_div (QuotientGroup.mk' (powMonoidHom (α := Kˣ) n).range) _ _))
  have hk : D.ker = (rationalMap h).range := by
    ext b
    change ((rep b : Kˣ) : powerClass K n) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact power_iff_lift h χ hc (hr b)
  let e := QuotientGroup.quotientMulEquivOfEq hk.symm
  refine ⟨(QuotientGroup.kerLift D).comp e.toMonoidHom,
    (QuotientGroup.kerLift_injective D).comp e.injective, ?_⟩
  intro b a ha
  exact class_unique h χ hc (hr b) ha
/-- Over the algebraic closure, scheme-surjectivity supplies all the lifts
needed by the Kummer map. -/
theorem isogeny_cokernel_embeds [IsAlgClosed L] [LocallyOfFiniteType A.hom]
    [Surjective h.left] [LocallyOfFiniteType h.left] (hc : IsCyclotomic h χ) :
    ∃ δ : ((Over.mk (𝟙 (Spec (.of K))) ⟶ B) ⧸ (rationalMap h).range) →* powerClass K n,
      Function.Injective δ ∧ ∀ b a, Represents h χ b a →
        δ (QuotientGroup.mk b) = (a : powerClass K n) :=
  cyclotomic_descent h χ hc fun b ↦
    Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective h
      (pointDomain K L).hom (extend L b)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
