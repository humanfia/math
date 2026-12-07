import Submission.Obl.dsol_gen_free_resolution.FreeCover

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Submission.Obl.dsol_gen_free_resolution

/-- A free object mapping onto the kernel gives the next differential. -/
def kernelFreeDifferential {X Y : LightCondAb} (f : X ⟶ Y) :
    freeCover (kernel f) ⟶ X := freeCoverπ (kernel f) ≫ kernel.ι f

@[reassoc (attr := simp)]
lemma kernelFreeDifferential_comp {X Y : LightCondAb} (f : X ⟶ Y) :
    kernelFreeDifferential f ≫ f = 0 := by
  simp [kernelFreeDifferential]

lemma exact_kernelFreeDifferential {X Y : LightCondAb} (f : X ⟶ Y) :
    (ShortComplex.mk _ _ (kernelFreeDifferential_comp f)).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  convert! freeCoverπ_epi (kernel f) using 1
  rw [← cancel_mono (kernel.ι f), kernel.lift_ι]
  rfl

/-- Iterating free covers of kernels gives a resolution in nonnegative chain degrees. -/
def chainResolution (M : LightCondAb) : ChainComplex LightCondAb ℕ :=
  ChainComplex.mk' (freeCover M) (freeCover (kernel (freeCoverπ M)))
    (kernelFreeDifferential (freeCoverπ M))
    (fun f ↦ ⟨_, kernelFreeDifferential f, kernelFreeDifferential_comp f⟩)

@[simp]
lemma chainResolution_X_zero (M : LightCondAb) : (chainResolution M).X 0 = freeCover M := rfl

@[simp]
lemma chainResolution_X_one (M : LightCondAb) :
    (chainResolution M).X 1 = freeCover (kernel (freeCoverπ M)) := rfl

@[simp]
lemma chainResolution_d_one_zero (M : LightCondAb) :
    (chainResolution M).d 1 0 = kernelFreeDifferential (freeCoverπ M) := by
  simp [chainResolution]

def chainResolutionXIso (M : LightCondAb) (n : ℕ) :
    (chainResolution M).X (n + 2) ≅
      freeCover (kernel ((chainResolution M).d (n + 1) n)) :=
  ChainComplex.mk'XIso _ _ _ _ n

lemma chainResolution_d (M : LightCondAb) (n : ℕ) :
    (chainResolution M).d (n + 2) (n + 1) =
      (chainResolutionXIso M n).hom ≫
        kernelFreeDifferential ((chainResolution M).d (n + 1) n) :=
  ChainComplex.mk'_d _ _ _ _ n

lemma chainResolution_free (M : LightCondAb) (n : ℕ) :
    FreeCoproduct ((chainResolution M).X n) := by
  obtain _ | _ | n := n
  · exact freeCover_freeCoproduct M
  · exact freeCover_freeCoproduct _
  · exact (freeCover_freeCoproduct _).of_iso (chainResolutionXIso M n).symm

lemma chainResolution_exactAt_succ (M : LightCondAb) (n : ℕ) :
    (chainResolution M).ExactAt (n + 1) := by
  have := freeCoverπ_epi (kernel ((chainResolution M).d (n + 1) n))
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.exact_iff_epi_kernel_lift]
  convert! epi_comp (chainResolutionXIso M n).hom
    (freeCoverπ (kernel ((chainResolution M).d (n + 1) n))) using 1
  rw [← cancel_mono (kernel.ι _), kernel.lift_ι]
  simp [chainResolution_d, kernelFreeDifferential]

def chainResolutionπ (M : LightCondAb) :
    chainResolution M ⟶ (ChainComplex.single₀ LightCondAb).obj M :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨freeCoverπ M, by simp⟩

@[simp]
lemma chainResolutionπ_f_zero (M : LightCondAb) :
    (chainResolutionπ M).f 0 = freeCoverπ M :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

lemma chainResolutionπ_quasiIso (M : LightCondAb) : QuasiIso (chainResolutionπ M) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        ⟨exact_kernelFreeDifferential (freeCoverπ M), freeCoverπ_epi M⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [chainResolution]) (by simp)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact chainResolution_exactAt_succ M n
    · apply ChainComplex.exactAt_succ_single_obj

end Submission.Obl.dsol_gen_free_resolution
