import GaussianModel.Foundations.Laurent.TwoVariables.GenericPointRadius
import GaussianModel.Foundations.Laurent.Transport.Basic
import GaussianModel.Foundations.Laurent.Transport.Slopes

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser
variable {F F' : Type} [OpField F] [OpField F'] {ι : Type*}
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  {σ τ D D' E : ℝ} {n p q : ℕ}

theorem Ser.Lifts.valAt {A X : Ser (Ser F)} (h : Lifts A X) (z : 0 ≤ D) (v : A ∈ ValAt 0 (-D)) : X ∈ ValAt (2 * D) (-D) := ValAt.of_approx fun n => by
  let S : Subring (Ser (Ser F)) := { ValAt (2 * D) 0 with one_mem' := ValAt.one, mul_mem' := fun h k => ValAt.mul_le h k }
  have e : A * A - A ∈ ValAt 0 (-2 * D) := sub_mem (ValAt.mul_le v v) (ValAt.mono v (by linarith))
  have w := ValAt.mono_radius (s := 2 * D) v (by linarith)
  obtain ⟨y, m, k⟩ := h.approx (S := S) (ValAt.mono (ValAt.tail e h.error (by linarith)) (by linarith)) n
  exact ⟨_, add_mem w (ValAt.mul_le (sub_mem (add_mem w w) (ValAt.mono ValAt.one (by linarith))) m), k⟩

namespace Cover
variable {Y Y' : Cover (Ser F) G} {Z : Cover (Ser F) H}

theorem liftSet_subset {Z Z' : Cover (Ser (Ser F)) G} {m : Link (Ser F) G} (h : Z.toLink.EntryIdempotentsMem (ValAt (F := F) 0 (-D))) (k : Z'.toLink.EntryIdempotentsMem (ValAt (F := F) 0 (-D')))
    (p : m.Poles E) (z : 0 ≤ D + E + D') : liftSet Z Z' m ⊆ ValAt (F := F) (2 * (D + E + D')) (-(D + E + D')) :=
  (isClosed_valAt ..).closure_subset_iff.2 fun _ ⟨_, l, s⟩ => l.valAt z <| s _ fun _ _ _ _ _ _ _ =>
    ValAt.mul_le (ValAt.mul (h _ _ _) (ValAt.C (p _ _ _))) (k _ _ _)

theorem Poles.slopeLE (h : Y.Poles D) : Y.SlopeLE (6 * D) := by
  obtain ⟨M, i, v, m⟩ := Y.exists_between deforms_taylor deforms_C
  obtain rfl := i.eq_between deforms_taylor deforms_C v
  have := h.nonneg
  exact ⟨by linarith, (m.mono (liftSet_subset (E := D) h.link.in_taylor h.link.in_C (by simpa) (by linarith))).slopeLE.mono (by linarith)⟩

namespace SlopeLE

theorem meromorphic (h : Y.SlopeLE σ) : Y.Meromorphic := let ⟨c, k⟩ := h.link _ (lt_add_one σ); ⟨-c, fun a b B => by simpa using (k a b B).2 0⟩
theorem mono (h : Y.SlopeLE σ) (l : σ ≤ τ) : Y.SlopeLE τ := ⟨h.nonneg.trans l, h.link.mono l⟩
theorem push (h : Y.SlopeLE σ) (π : G →ₜ* H) : (Y.push π).SlopeLE σ := ⟨h.nonneg, by simpa using h.link.push π⟩
theorem prod (h : Y.SlopeLE σ) (k : Z.SlopeLE σ) : (Y.prod Z).SlopeLE σ := ⟨h.nonneg, by simpa using h.link.prod k.link⟩

theorem of_iso (h : Y'.SlopeLE σ) (i : Y ≋ Y') (k : Y.Meromorphic) : Y.SlopeLE σ := by
  obtain ⟨m, i⟩ := i; obtain ⟨D, p⟩ := i.meromorphic k h.meromorphic
  exact ⟨h.nonneg, i.transport_eq ▸ ((p.in_taylor.slopeLE.mono h.nonneg).mul h.link).mul (p.in_C.slopeLE.mono h.nonneg).inv⟩

end SlopeLE

theorem slope_nonneg (Y : Cover (Ser F) G) : 0 ≤ Y.slope := Real.sInf_nonneg fun _ h => h.nonneg

theorem Meromorphic.slopeLE (h : Y.Meromorphic) : Y.SlopeLE Y.slope := ⟨Y.slope_nonneg, fun r l =>
  let ⟨_, k, l⟩ := exists_lt_of_csInf_lt (s := {σ | Y.SlopeLE σ}) ⟨_, h.choose_spec.slopeLE⟩ l; k.link r l⟩

@[simp] theorem slopeLE_map_iff {φ : F →ₒ F'} : (Y.image (Ser.map φ)).SlopeLE σ ↔ Y.SlopeLE σ := by
  constructor <;> exact fun h => ⟨h.1, by simpa [Link.slopeLE_map_iff (scales_map φ)] using h.2⟩

@[simp] theorem slope_map (φ : F →ₒ F') : (Y.image (Ser.map φ)).slope = Y.slope := by simp [slope]

namespace Tame

theorem slopeLE (h : Y.Tame) : Y.SlopeLE 0 := h
theorem meromorphic (h : Y.Tame) : Y.Meromorphic := h.slopeLE.meromorphic
theorem push (h : Y.Tame) (π : G →ₜ* H) : (Y.push π).Tame := h.slopeLE.push π
theorem prod (h : Y.Tame) (k : Z.Tame) : (Y.prod Z).Tame := h.slopeLE.prod k
theorem of_iso (h : Y'.Tame) (i : Y ≋ Y') (k : Y.Meromorphic) : Y.Tame := h.slopeLE.of_iso i k
theorem map (h : Y.Tame) (φ : F →ₒ F') : (Y.image (Ser.map φ)).Tame := slopeLE_map_iff.2 h

end Tame

theorem Poles.tame (h : Y.Poles 0) : Y.Tame := h.slopeLE.mono (by simp)
@[simp] theorem tame_one : (1 : Cover (Ser F) G).Tame := poles_one.tame
@[simp] theorem tame_map_iff {φ : F →ₒ F'} : (Y.image (Ser.map φ)).Tame ↔ Y.Tame := slopeLE_map_iff
end Cover
end GaussianFoundations.Laurent
