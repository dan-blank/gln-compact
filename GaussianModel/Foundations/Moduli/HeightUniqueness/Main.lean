import GaussianModel.Foundations.Moduli.Height.Main
import GaussianModel.Foundations.Moduli.Subcurve.Main
import GaussianModel.Foundations.CodesAndCurves.Rigidity.Main
import GaussianModel.Foundations.Statement.Moduli

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Galois Filter Topology GaussianFoundations.Flow GaussianFoundations.Rigid
open _root_.GaussianFoundations.Moduli.Height
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] {c : SmoothCurve L} {τ : PartialFieldEmb c.field L'} {B : L.Sub Unit}

namespace Same

variable (M : Measures c τ)
include M

theorem grows (a : c.Alg B) (b : Bdl (τ B)) : ∃ C, ∀ z, Bdl (τ (c.tr z B)) ∧ ht (τ (c.tr z B)) ≤ C * line.exp z :=
  ⟨ht (τ B), fun z => (M.flow a b z).imp_right fun e => by rw [e, mul_comm]⟩

variable [Sheaves L'] (P : Rules.SmoothingHypothesisPrice L')
include P

theorem exists_factor (o : Off c B) (b : Bdl (τ B)) {ξ} (moves : c.flow ξ B ≠ B) :
    ∃ d ≥ 0, ht (τ B) = d * ht B ∧ ∀ a, ht (τ (step ⊥ B a)) = d * ht (step ⊥ B a) := by
  obtain ⟨s, rfl⟩ : ∃ s : Subcurve.Seed c.toCurve, s.B = B := ⟨⟨B, o.alg, o.bdl, o.on, Subcurve.injective_tr o.alg o.bdl moves⟩, rfl⟩
  obtain ⟨φ, e⟩ : ∃ φ : PartialRankEmbedding s.curve.Alg L', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ X = φ X := ⟨τ.toPartialRankEmbedding.restrict s.alg_le, fun _ => rfl⟩
  have code z : c.tr z s.B = s.curve.A z := by rw [Subcurve.Seed.curve]
  have H : IsImage s.curve.C.toClass φ :=
    ⟨fun g _ x => by simpa only [e] using τ.map_perm g (s.alg_le x), fun x => by simpa only [e] using M.neutral x⟩
  obtain ⟨d, S⟩ := H.scales P (by simpa only [e, code] using grows M o.alg b)
  have q : IsSubbundlePair ⊥ s.B := ⟨Bdl.bot, o.bdl, bot_le⟩
  have m : s.curve.Alg s.B := by simpa [← code] using s.curve.alg_code 1
  simp only [e]
  exact ⟨d, S.nonneg, S.ht_eq m o.bdl, fun a => S.ht_eq (s.curve.square.alg_step (Class.bot _) m q a) (bundle_step q a)⟩

end Same

end GaussianFoundations.Moduli
