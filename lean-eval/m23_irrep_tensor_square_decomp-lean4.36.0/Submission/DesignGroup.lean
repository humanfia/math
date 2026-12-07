import Submission.Design

namespace Submission.M23

namespace Design


abbrev Ambient := Equiv.Perm Point × Equiv.Perm Block

def pairedGeneratorA : Ambient := (generatorA, blockGeneratorA)
def pairedGeneratorB : Ambient := (generatorB, blockGeneratorB)

def designGroup : Subgroup Ambient :=
  Subgroup.closure {pairedGeneratorA, pairedGeneratorB}

abbrev GroupType := designGroup

instance : MulAction GroupType Point where
  smul g x := g.1.1 x
  one_smul := by intros; rfl
  mul_smul := by intros; rfl

instance : MulAction GroupType Block where
  smul g i := g.1.2 i
  one_smul := by intros; rfl
  mul_smul := by intros; rfl

def Compatible (g : Ambient) : Prop :=
  ∀ i x, Incident (g.2 i) (g.1 x) ↔ Incident i x

theorem compatible_one : Compatible 1 := by
  intro i x
  rfl

theorem compatible_mul {g h : Ambient} (hg : Compatible g) (hh : Compatible h) :
    Compatible (g * h) := by
  intro i x
  change Incident (g.2 (h.2 i)) (g.1 (h.1 x)) ↔ Incident i x
  exact (hg (h.2 i) (h.1 x)).trans (hh i x)

theorem compatible_inv {g : Ambient} (hg : Compatible g) : Compatible g⁻¹ := by
  intro i x
  change Incident (g.2⁻¹ i) (g.1⁻¹ x) ↔ Incident i x
  have h := hg (g.2⁻¹ i) (g.1⁻¹ x)
  set_option maxRecDepth 10000 in
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h.symm

theorem compatible_pairedGeneratorA : Compatible pairedGeneratorA := by
  exact blockGeneratorA_incidence

theorem compatible_pairedGeneratorB : Compatible pairedGeneratorB := by
  exact blockGeneratorB_incidence

theorem compatible (g : GroupType) : Compatible g := by
  refine Subgroup.closure_induction
    (p := fun a : Ambient => fun _ => Compatible a) ?_ ?_ ?_ ?_ g.property
  · rintro a (rfl | rfl)
    · exact compatible_pairedGeneratorA
    · exact compatible_pairedGeneratorB
  · exact compatible_one
  · exact fun _ _ _ _ => compatible_mul
  · exact fun _ _ => compatible_inv

def blockLetter : Int → Equiv.Perm Block
  | 1 => blockGeneratorA
  | -1 => blockGeneratorA⁻¹
  | 2 => blockGeneratorB
  | -2 => blockGeneratorB⁻¹
  | _ => 1

def pairedLetter (i : Int) : Ambient := (letter i, blockLetter i)

def evaluatePairedWord (w : List Int) : Ambient :=
  (w.map pairedLetter).prod

theorem pairedLetter_mem (i : Int) : pairedLetter i ∈ designGroup := by
  rcases i with n | n
  · rcases n with _ | n
    · exact designGroup.one_mem
    · rcases n with _ | n
      · exact Subgroup.subset_closure
          (by simp [pairedLetter, letter, blockLetter, pairedGeneratorA, pairedGeneratorB])
      · rcases n with _ | n
        · exact Subgroup.subset_closure
            (by simp [pairedLetter, letter, blockLetter, pairedGeneratorA, pairedGeneratorB])
        · exact designGroup.one_mem
  · rcases n with _ | n
    · change pairedGeneratorA⁻¹ ∈ designGroup
      exact designGroup.inv_mem (Subgroup.subset_closure (by simp))
    · rcases n with _ | n
      · change pairedGeneratorB⁻¹ ∈ designGroup
        exact designGroup.inv_mem (Subgroup.subset_closure (by simp))
      · exact designGroup.one_mem

theorem evaluatePairedWord_mem (w : List Int) : evaluatePairedWord w ∈ designGroup := by
  induction w with
  | nil => exact designGroup.one_mem
  | cons i w ih =>
      simpa [evaluatePairedWord] using designGroup.mul_mem (pairedLetter_mem i) ih

@[simp] theorem evaluatePairedWord_point (w : List Int) :
    (evaluatePairedWord w).1 = evaluateWord w := by
  induction w with
  | nil => simp [evaluatePairedWord, evaluateWord]
  | cons i w ih =>
      change letter i * (evaluatePairedWord w).1 = letter i * evaluateWord w
      rw [ih]

end Design

end Submission.M23
