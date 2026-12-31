import GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl
import GaussianModel.SteinbergRankThree.Shimura.FrobeniusFlow
import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.MatchingPairs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergForm

noncomputable section
set_option maxSynthPendingDepth 3

namespace SteinbergRankThree.Descent.Representation
open GaussianFoundations Filter Topology InnerProductSpace Matrix BoundedContinuousFunction

variable [Datum] {Z : Flow} {W : Weil Z} {N : Type} [NormedAddCommGroup N] [InnerProductSpace ℝ N] (π : W.pairs →* N →ₗᵢ[ℝ] N) (f : SteinbergForm)

variable (W) in
def galois : W.pairs →* (W.artin embE).group := ((MonoidHom.fst _ _).comp W.pairs.subtype).codRestrict _ fun φ => W.exists_pair_iff.1 ⟨_, φ.2⟩

def lift (z : (W.artin embE).group) : W.pairs := ⟨_, (W.exists_pair_iff.2 z.2).choose_spec⟩

@[simp] theorem lift_fst (z : (W.artin embE).group) : (lift z).1.1 = z := rfl

variable (W) in
def compact : Subgroup Z := Z.ker ⊓ (W.artin embE).group

instance : CompactSpace (compact W) := isCompact_iff_compactSpace.1 (Z.isCompact_ker.inter_right (Subgroup.isClosed_of_isOpen _ (Artin.isOpen_group _)))

def phase : (W.artin embE).group →ₜ* compact W :=
  ⟨(Z.phase.comp (Subgroup.subtype _)).codRestrict _ fun z => ⟨Z.pos_phase _, mul_mem (W.real_mem_group ..) z.2⟩,
    (Z.continuous_phase.comp continuous_subtype_val).subtype_mk _⟩

variable (N) in
abbrev Pairing := Addrˣ →ᵇ N →L[ℝ] ℂ

variable {π f} {B : Pairing N}

variable (π f) in
structure Family where
  d : ℕ
  pos : 0 < d
  τ : (W.artin embE).group →ₜ* unitaryGroup (Fin d) ℂ
  Y : Addrˣ → (Fin d → ℂ) →ₗ[ℝ] N
  faithful (u) : (∀ h (c : ℂ), Y h (c • u) = 0) → u = 0
  act (φ : W.pairs) (z) (h u) : φ.1.1 = z.1 → π φ⁻¹ (Y (φ.1.2 * h) ((τ z).1 *ᵥ u)) = Y h u
  relation {ι : Type} [Fintype ι] (c : ι → ℂ) (h : ι → Addrˣ) (u) : (∀ x s, ∑ i, c i * f.φ (x * h i) s = 0) → ∑ i, Y (h i) (c i • u) = 0

end SteinbergRankThree.Descent.Representation
