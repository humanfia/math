import Submission.Transversals

namespace Submission.M23.Design

open MulAction

noncomputable instance groupTypeFintype : Fintype GroupType := Fintype.ofFinite GroupType

noncomputable local instance subgroupFintype {H : Type*} [Group H] [Finite H]
    (K : Subgroup H) : Fintype K := Fintype.ofFinite K

noncomputable local instance orbitFintype {H X : Type*} [Group H] [MulAction H X]
    [Finite X] (x : X) : Fintype (orbit H x) := Fintype.ofFinite _

/-- The subgroup fixing the first `n` distinguished points. -/
def fixingFirst (n : Nat) : Subgroup GroupType where
  carrier := {g | ∀ j : Fin n, g • pointOfNat j.val = pointOfNat j.val}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh j
    rw [mul_smul, hh j, hg j]
  inv_mem' := by
    intro g hg j
    apply (MulAction.injective g)
    simp [hg j]

@[simp] theorem mem_fixingFirst {n : Nat} {g : GroupType} :
    g ∈ fixingFirst n ↔ ∀ j : Fin n, g • pointOfNat j.val = pointOfNat j.val :=
  Iff.rfl

/-- A certified word at level `n` is an element of the subgroup fixing all
earlier distinguished points. -/
def levelElement (level : Fin 6) (w : List Int)
    (hw : w ∈ WordData.levelWords level.val) : fixingFirst level.val :=
  ⟨⟨evaluatePairedWord w, evaluatePairedWord_mem w⟩, fun j => by
    change (evaluatePairedWord w).1 (pointOfNat j.val) = pointOfNat j.val
    rw [evaluatePairedWord_point]
    exact levelWords_fix_earlier level w hw j⟩

def levelImageList (level : Fin 6) : List Point :=
  (WordData.levelWords level.val).map fun w => evaluateWord w (pointOfNat level.val)

theorem levelImageList_nodup (level : Fin 6) : (levelImageList level).Nodup :=
  levelWords_images_nodup level

theorem levelImageList_length (level : Fin 6) :
    (levelImageList level).length = expectedOrbitSize level.val := by
  simp only [levelImageList, List.length_map]
  exact levelWords_length level

/-- The finite set in which the orbit at each level is forced to lie.  At the
first four levels this only records that earlier points are fixed.  At levels
four and five it also records the unique Witt block through points `0,1,2,3`. -/
def AllowedN (n : Nat) (x : Point) : Prop :=
  (∀ j : Fin n, x ≠ pointOfNat j.val) ∧
    (n = 4 → ¬ Incident (queryBlock 0) x) ∧
    (n = 5 → Incident (queryBlock 0) x)

instance (n : Nat) : DecidablePred (AllowedN n) := fun _ => by
  unfold AllowedN
  infer_instance

def allowedFinset (level : Fin 6) : Finset Point :=
  Finset.univ.filter (AllowedN level.val)

theorem allowedFinset_card (level : Fin 6) :
    (allowedFinset level).card = expectedOrbitSize level.val := by
  revert level
  set_option maxRecDepth 100000 in
    decide

theorem fixes_queryBlock_zero_of_fixes_four (g : fixingFirst 4) :
    g.1.1.2 (queryBlock 0) = queryBlock 0 := by
  apply (query_unique 0 _).mp
  intro x hx
  have hxlt : x.val < 4 := by
    revert x
    decide
  have hpx : g.1.1.1 x = x := by
    have heq : pointOfNat x.val = x := by
      apply Fin.ext
      simp [pointOfNat, Nat.mod_eq_of_lt x.isLt]
    have hfix := g.property ⟨x.val, hxlt⟩
    change g.1.1.1 (pointOfNat x.val) = pointOfNat x.val at hfix
    simpa only [heq] using hfix
  have hmem : Incident (queryBlock 0) x :=
    (query_unique 0 (queryBlock 0)).mpr rfl x hx
  simpa [hpx] using (compatible g.1 (queryBlock 0) x).mpr hmem

set_option maxRecDepth 100000 in
theorem orbit_subset_allowed (level : Fin 6) :
    orbit (fixingFirst level.val) (pointOfNat level.val) ⊆ allowedFinset level := by
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  change g • pointOfNat level.val ∈ Finset.univ.filter (AllowedN level.val)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro j hEq
    have hfix := g.property j
    have hbase : pointOfNat level.val = pointOfNat j.val := by
      apply MulAction.injective g.1
      exact hEq.trans hfix.symm
    have hvals : level.val = j.val := by
      have hlevel23 : level.val < 23 := level.isLt.trans (show 6 < 23 by decide)
      have hj23 : j.val < 23 := j.isLt.trans hlevel23
      simpa [pointOfNat, Nat.mod_eq_of_lt hlevel23, Nat.mod_eq_of_lt hj23] using
        congrArg Fin.val hbase
    exact (Nat.ne_of_gt j.isLt) hvals
  constructor
  · intro hlevel
    have hlevel' : level = (4 : Fin 6) := Fin.ext hlevel
    subst level
    let g4 : fixingFirst 4 := ⟨g.1, g.property⟩
    have hblock := fixes_queryBlock_zero_of_fixes_four g4
    have hcompat := compatible g.1 (queryBlock 0) (pointOfNat 4)
    change ¬ Incident (queryBlock 0) (g.1.1.1 (pointOfNat 4))
    rw [hblock] at hcompat
    have hnot : ¬ Incident (queryBlock 0) (pointOfNat 4) := by
      set_option maxRecDepth 100000 in
        decide
    exact fun h => hnot (hcompat.mp h)
  · intro hlevel
    have hlevel' : level = (5 : Fin 6) := Fin.ext hlevel
    subst level
    let g4 : fixingFirst 4 :=
      ⟨g.1, fun j => g.property ⟨j.val, j.isLt.trans (by decide)⟩⟩
    have hblock := fixes_queryBlock_zero_of_fixes_four g4
    have hcompat := compatible g.1 (queryBlock 0) (pointOfNat 5)
    change Incident (queryBlock 0) (g.1.1.1 (pointOfNat 5))
    rw [hblock] at hcompat
    apply hcompat.mpr
    set_option maxRecDepth 100000 in
      decide

theorem levelImageList_subset_orbit (level : Fin 6) :
    ∀ x ∈ levelImageList level,
      x ∈ orbit (fixingFirst level.val) (pointOfNat level.val) := by
  intro x hx
  simp only [levelImageList, List.mem_map] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨levelElement level w hw, ?_⟩
  change (evaluatePairedWord w).1 (pointOfNat level.val) =
    evaluateWord w (pointOfNat level.val)
  rw [evaluatePairedWord_point]

theorem card_level_orbit (level : Fin 6) :
    Fintype.card (orbit (fixingFirst level.val) (pointOfNat level.val)) =
      expectedOrbitSize level.val := by
  let images := (levelImageList level).toFinset
  let lower : {x // x ∈ images} →
      orbit (fixingFirst level.val) (pointOfNat level.val) := fun x =>
    ⟨x.1, levelImageList_subset_orbit level x.1 (by
      have hx := x.2
      change x.1 ∈ (levelImageList level).toFinset at hx
      exact List.mem_toFinset.mp hx)⟩
  have hlower : Fintype.card {x // x ∈ images} ≤
      Fintype.card (orbit (fixingFirst level.val) (pointOfNat level.val)) :=
    Fintype.card_le_of_injective lower fun _ _ h =>
      Subtype.ext (congrArg (fun z : orbit (fixingFirst level.val)
        (pointOfNat level.val) => z.1) h)
  have himages : Fintype.card {x // x ∈ images} = expectedOrbitSize level.val := by
    rw [Fintype.card_coe]
    simp only [images, List.toFinset_card_of_nodup (levelImageList_nodup level)]
    exact levelImageList_length level
  let upper : orbit (fixingFirst level.val) (pointOfNat level.val) →
      {x // x ∈ allowedFinset level} := fun x =>
    ⟨x.1, orbit_subset_allowed level x.2⟩
  have hupper : Fintype.card (orbit (fixingFirst level.val) (pointOfNat level.val)) ≤
      Fintype.card {x // x ∈ allowedFinset level} :=
    Fintype.card_le_of_injective upper fun _ _ h =>
      Subtype.ext (congrArg (fun z : {x // x ∈ allowedFinset level} => z.1) h)
  have hallowed : Fintype.card {x // x ∈ allowedFinset level} =
      expectedOrbitSize level.val := by
    rw [Fintype.card_coe, allowedFinset_card]
  omega

theorem fixingFirst_zero : fixingFirst 0 = ⊤ := by
  ext g
  simp [fixingFirst]

theorem fixingFirst_six : fixingFirst 6 = ⊥ := by
  ext g
  constructor
  · intro hg
    have hfix : ∀ n : Fin 6, g • pointOfNat n.val = pointOfNat n.val := hg
    have hg1 : g = 1 := fixes_six g hfix
    exact Subgroup.mem_bot.mpr hg1
  · intro hg
    have hg1 : g = 1 := Subgroup.mem_bot.mp hg
    subst g
    simp

/-- Adding the next fixed point agrees with taking a stabilizer inside the
previous level of the tower. -/
def stabilizerFixingFirstEquiv (n : Nat) :
    stabilizer (fixingFirst n) (pointOfNat n) ≃* fixingFirst (n + 1) where
  toFun g :=
    ⟨g.1.1, fun j => by
      by_cases hj : j.val < n
      · exact g.1.property ⟨j.val, hj⟩
      · have hjn : j.val = n := by omega
        simpa only [subgroup_smul_def, hjn] using (mem_stabilizer_iff.mp g.property)⟩
  invFun g :=
    ⟨⟨g.1, fun j => g.property ⟨j.val, j.isLt.trans (Nat.lt_succ_self n)⟩⟩,
      g.property ⟨n, Nat.lt_succ_self n⟩⟩
  left_inv g := rfl
  right_inv g := rfl
  map_mul' _ _ := rfl

theorem card_fixingFirst_step (level : Fin 6) :
    expectedOrbitSize level.val * Fintype.card (fixingFirst (level.val + 1)) =
      Fintype.card (fixingFirst level.val) := by
  have hcard :
      Fintype.card (stabilizer (fixingFirst level.val) (pointOfNat level.val)) =
        Fintype.card (fixingFirst (level.val + 1)) :=
    Fintype.card_congr (stabilizerFixingFirstEquiv level.val).toEquiv
  rw [← card_level_orbit level, ← hcard]
  exact card_orbit_mul_card_stabilizer_eq_card_group
    (fixingFirst level.val) (pointOfNat level.val)

theorem card_groupType : Fintype.card GroupType = 10200960 := by
  have h0 := card_fixingFirst_step (0 : Fin 6)
  have h1 := card_fixingFirst_step (1 : Fin 6)
  have h2 := card_fixingFirst_step (2 : Fin 6)
  have h3 := card_fixingFirst_step (3 : Fin 6)
  have h4 := card_fixingFirst_step (4 : Fin 6)
  have h5 := card_fixingFirst_step (5 : Fin 6)
  have h6 : Fintype.card (fixingFirst 6) = 1 := by
    rw [fixingFirst_six]
    simp
  have htop : Fintype.card (fixingFirst 0) = Fintype.card GroupType := by
    rw [fixingFirst_zero]
    simp
  change 23 * Fintype.card (fixingFirst 1) = Fintype.card (fixingFirst 0) at h0
  change 22 * Fintype.card (fixingFirst 2) = Fintype.card (fixingFirst 1) at h1
  change 21 * Fintype.card (fixingFirst 3) = Fintype.card (fixingFirst 2) at h2
  change 20 * Fintype.card (fixingFirst 4) = Fintype.card (fixingFirst 3) at h3
  change 16 * Fintype.card (fixingFirst 5) = Fintype.card (fixingFirst 4) at h4
  change 3 * Fintype.card (fixingFirst 6) = Fintype.card (fixingFirst 5) at h5
  rw [h6] at h5
  rw [htop] at h0
  omega

end Submission.M23.Design
