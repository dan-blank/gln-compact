import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharactersAndSystems
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.TensorPower
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.ExactLift
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.LocalParameterValues
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeClasses
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.InverseRoots
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.BaseChangeParameter
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.FrobeniusCycles
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.TensorInduction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.AsaiLift

open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar)
open QuaternionForms (WeilGroup)
open SemidirectProduct (inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top GeneralLinearForms.Twisted.AsaiFrobeniusLemmas

namespace WeilFormLifts
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E] {F : Pre} {w w' : F.W} {p : Nat.Primes}

theorem sep (h2 : St_hecke) {c c' : IC E} (h : ∀ χ : IC E →ₜ* Circle, (χ c : ℂ) = χ c') : c = c' := by
  have o : ∀ χ : IC E →ₜ* Circle, χ (c / c') = 1 := fun χ => by rw [map_div, Circle.ext (h χ), div_self']
  by_contra n
  obtain ⟨χ, a, -⟩ := h2.1 (IC E) (.mk' (fun c => .ofAdd (GaussianFoundations.Ideles.pos c)) GaussianFoundations.Ideles.pos_mul) ⊥
    (isProperMap_iff_isCompact_preimage.2 ⟨GaussianFoundations.Ideles.continuous_pos, fun _ => GaussianFoundations.Ideles.instFacts.5⟩) (fun t => ⟨_, GaussianFoundations.Ideles.pos_real t⟩)
    isClosed_singleton ((commutator_eq_bot_iff_center_eq_top _).2 CommGroup.center_eq_top).le (c / c') (by simpa [div_eq_one] using n)
  exact a (o χ)

def Same (w w' : F.W) : Prop := F.gal w' = F.gal w ∧ ∀ (E : Type) [Field E] [NumberField E] (j : E →+* Qbar), w ∈ F.H j → F.a j w' = F.a j w

theorem mem {j : E →+* Qbar} (h : F.gal w' = F.gal w) (a : w ∈ F.H j) : w' ∈ F.H j := Pre.mem_H.2 (h ▸ Pre.mem_H.1 a)

theorem same (h2 : St_hecke) {R : Family} {e : Qbar →+* PadicAlgCl p} {g} (a : F.Matches R e g w) (b : F.Matches R e g w') : Same w w' :=
  have k : F.gal w' = F.gal w := AlgEquiv.ext fun x => e.injective ((b.1 x).trans (a.1 x).symm)
  ⟨k, fun E _ _ j h => sep h2 fun χ => (b.2 E j χ (mem k h)).trans (a.2 E j χ h).symm⟩

theorem mem_iff {R : Family} {e : Qbar →+* PadicAlgCl p} {g} (a : F.Matches R e g w) (j : E →+* Qbar) : w ∈ F.H j ↔ g ∈ CompletionLanglandsSubgroup (e.comp j) := by
  rw [Pre.mem_H, mem_embeddingStabilizer_iff_forall]
  exact forall_congr' fun x => by rw [RingHom.comp_apply, ← a.1, e.injective.eq_iff]

variable [IsGalois K N] {D : Datum K N} {i : N →+* Qbar} {m : ℕ} (r : Param (F.WeilFormLGroup D i) m) {G G' : F.WeilFormLGroup D i}

theorem conj (h11 : St_class) (W : F.IsWeil) (s : Same G.1.2 G'.1.2) {t : ∀ k, D.X k → ℕ → ℂ} (a : ∀ k (x : D.X k) (n : ℕ), G.1.1.right ^ n • x = x → cycleEntryTrace G.1.1 k x n = t k x n)
    (b : ∀ k (x : D.X k) (n : ℕ), G'.1.1.right ^ n • x = x → cycleEntryTrace G'.1.1 k x n = t k x n) : IsConj (r G) (r G') := by
  obtain ⟨E, _, _, j, hj, h⟩ := h11 F W K N D i m r G
  obtain ⟨o, h⟩ := h _ (mem s.1 hj) (s.2 E j hj)
  exact h G' rfl fun k x n e => (a k x n e).trans (b k x n (by rwa [Pre.Over.unique G'.2 o])).symm

theorem trace {U V : UnitaryMatrixGroup₂ m} (h : IsConj U V) : U.val.trace = V.val.trace := Par.trace_conj (.id _) h

variable {M : Model} {θ : M.Z →ₜ* F.W} {e : Qbar →+* PadicAlgCl p}

end WeilFormLifts
open WeilFormLifts

end GeneralLinearForms.WeilForms
