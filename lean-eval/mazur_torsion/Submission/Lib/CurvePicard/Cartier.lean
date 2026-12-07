import Submission.Lib.CurvePicard.PicardClasses
namespace Submission.Lib.CurvePicard
open AlgebraicGeometry CategoryTheory Filter Topology TopologicalSpace Picard
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X]
/-- Stalk units viewed as nonzero rational functions. -/
abbrev rationalUnit (x : X) : (X.presheaf.stalk x)ˣ →* X.functionFieldˣ :=
  Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom
theorem rationalUnit_injective (x : X) : Function.Injective (rationalUnit x) :=
  fun _ _ h => Units.ext <| IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    (congrArg Units.val h)
omit [IsIntegral X] in
theorem exists_unitGerm {x : X} (a : (X.presheaf.stalk x)ˣ) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)ˣ), unitGerm U x hx s = a := by
  obtain ⟨V, hxV, t, ht⟩ := X.presheaf.exists_germ_eq a.val
  have hx := (X.mem_basicOpen t x hxV).mpr (ht ▸ a.isUnit)
  let h := X.toRingedSpace.isUnit_res_basicOpen t
  refine ⟨X.basicOpen t, hx, h.unit, Units.ext ?_⟩
  change X.presheaf.germ _ x hx h.unit.val = _
  rw [h.unit_spec]
  exact (X.presheaf.germ_res_apply (X.basicOpen_le t).hom x hx t).trans ht
theorem rationalUnit_germ {U : X.Opens} [Nonempty U] (x : X) (hx : x ∈ U) (s : Γ(X,U)ˣ) :
    rationalUnit x (unitGerm U x hx s) =
      Units.map (X.germToFunctionField U).hom.toMonoidHom s :=
  Units.ext <| X.algebraMap_germ_eq_germToFunctionField hx s.val
theorem generic_of_eventually {x : X} {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    p (genericPoint X) :=
  ((genericPoint_spec X).specializes (Set.mem_univ x)).pure_le_nhds hp
/-- A family of stalk units is regular at a point precisely when, as rational
functions, its values agree near that point. -/
theorem regularAt_iff {x : X} {a : Families X} :
    a ∈ regularAt X x ↔ ∀ᶠ y in 𝓝 x, rationalUnit y (a y) = rationalUnit x (a x) := by
  constructor
  · rintro ⟨U, hx, s, hs⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    rw [hs y hy, hs x hx, rationalUnit_germ, rationalUnit_germ]
  · intro h
    obtain ⟨U, hx, s, hs⟩ := exists_unitGerm (a x)
    obtain ⟨V, hV, hopen, hxV⟩ := mem_nhds_iff.mp h
    let W : X.Opens := ⟨V, hopen⟩ ⊓ U
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    refine ⟨W, ⟨hxV, hx⟩, unitRes inf_le_right s, fun y hy => (rationalUnit_injective y) ?_⟩
    rw [unitGerm_res, hV hy.1, ← hs, rationalUnit_germ, rationalUnit_germ]
/-- Regular invertible rational functions comprise an open condition. -/
theorem eventually_unit {x : X} {c : X.functionFieldˣ} (h : c ∈ (rationalUnit x).range) :
    ∀ᶠ y in 𝓝 x, c ∈ (rationalUnit y).range := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨U, hx, s, rfl⟩ := exists_unitGerm a
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  exact ⟨unitGerm U y hy s, (rationalUnit_germ y hy s).trans (rationalUnit_germ x hx s).symm⟩
namespace Cartier
/-- The group of Cartier divisors modulo the globally principal divisors. -/
abbrev ClassGroup (X : Scheme.{u}) [IsIntegral X] :=
  LocalEquations.Classes (fun x : X => (rationalUnit x).range)
abbrev genericValue (X : Scheme.{u}) [IsIntegral X] : Families X →* X.functionFieldˣ :=
  (rationalUnit (genericPoint X)).comp (Pi.evalMonoidHom _ (genericPoint X))
theorem genericValue_eq {a : Families X} {x : X} (ha : a ∈ regularAt X x) :
    genericValue X a = rationalUnit x (a x) :=
  generic_of_eventually (regularAt_iff.mp ha)
/-- Send the local frame of a line bundle to its value at the generic point. -/
def ofPicard (X : Scheme.{u}) [IsIntegral X] : Picard.Group X →* ClassGroup X :=
  LocalEquations.pull id continuous_id (genericValue X) fun x _ ha =>
    ⟨_, (genericValue_eq (x := x) ha).symm⟩
theorem ofPicard_injective : Function.Injective (ofPicard X) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro a ha
  induction a using QuotientGroup.induction_on with
  | H e =>
    change ofPicard X (QuotientGroup.mk e) = 1 at ha
    obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff _).mp ha
    change ∀ x : X, genericValue X (e.val x) / c ∈ (rationalUnit x).range at hc
    choose b hb using hc
    change QuotientGroup.mk e = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨fun y => e.val y y / b y, fun x => regularAt_iff.mpr ?_⟩
    filter_upwards [e.property x] with y hy
    have ht := genericValue_eq (x := y) hy
    rw [map_div] at ht
    change _ = rationalUnit y (e.val y y / e.val x y) at ht
    rw [map_div] at ht
    change rationalUnit y (e.val x y / (e.val y y / b y)) =
      rationalUnit x (e.val x x / (e.val x x / b x))
    simp only [map_div, hb, div_div_eq_mul_div, mul_div_cancel_left]
    rw [div_eq_div_iff_mul_eq_mul] at ht
    rw [div_eq_div_iff_mul_eq_mul]
    rw [map_mul, hb, mul_assoc, div_mul_cancel]
    simpa only [mul_comm] using ht
private def stalkFrame (x : X) (a : X.functionFieldˣ) : (X.presheaf.stalk x)ˣ :=
  open Classical in if h : a ∈ (rationalUnit x).range then h.choose else 1
private theorem rationalUnit_stalkFrame {x : X} {a : X.functionFieldˣ}
    (ha : a ∈ (rationalUnit x).range) : rationalUnit x (stalkFrame x a) = a := by
  rw [stalkFrame, dite_eq_left ha]
  exact ha.choose_spec
theorem ofPicard_surjective : Function.Surjective (ofPicard X) := by
  intro a
  induction a using QuotientGroup.induction_on with
  | H e =>
    let frame (x : X) : Families X := fun y => stalkFrame y (e.val x / e.val y)
    have valid (x : X) : ∀ᶠ y in 𝓝 x, e.val x / e.val y ∈ (rationalUnit y).range := by
      filter_upwards [e.property x] with y hy
      simpa only [inv_div] using (rationalUnit y).range.inv_mem hy
    have hframe (x : X) : ∀ᶠ y in 𝓝 x, frame y / frame x ∈ regularAt X y := by
      filter_upwards [valid x, eventually_eventually_nhds.mpr (valid x)] with y hval hxy
      apply regularAt_iff.mpr
      have atPoint : e.val y / e.val y ∈ (rationalUnit y).range := by simp
      filter_upwards [valid y, hxy] with z hyz hxz
      simp only [Pi.div_apply, map_div, frame, rationalUnit_stalkFrame hyz,
        rationalUnit_stalkFrame hxz, rationalUnit_stalkFrame atPoint,
        rationalUnit_stalkFrame hval, div_div_div_cancel_right]
    let l : LocalEquations.equations (regularAt X) := ⟨frame, hframe⟩
    refine ⟨QuotientGroup.mk l, ?_⟩
    apply (QuotientGroup.eq_iff_div_mem).mpr
    refine ⟨(e.val (genericPoint X))⁻¹, fun x => ?_⟩
    change genericValue X (frame x) / e.val x / (e.val (genericPoint X))⁻¹ ∈ _
    rw [show genericValue X (frame x) = e.val x / e.val (genericPoint X) from
      rationalUnit_stalkFrame (generic_of_eventually (valid x))]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
/-- Line bundle classes on an integral scheme are Cartier classes. -/
def picardEquiv (X : Scheme.{u}) [IsIntegral X] : Picard.Group X ≃* ClassGroup X :=
  MulEquiv.ofBijective (ofPicard X) ⟨ofPicard_injective, ofPicard_surjective⟩
end Cartier
end
end Submission.Lib.CurvePicard
