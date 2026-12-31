import GaussianModel.Foundations.Laurent.Transport.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser
variable {R F F' : Type} [OpField R] [OpField F] [OpField F'] {T U ι : Type*} [MeasurableSpace T] [MeasurableSpace U]
  {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H]
  {a b : Frame} {σ τ c : ℝ} {s : Scalar (Ser (Ser F))}
set_option linter.unusedSectionVars false

namespace Label

variable {u : Label (Ser (Ser F)) T} {v : Label (Ser (Ser F)) U} {x y : Label (Ser (Ser F)) G}

theorem In.slopeLE (h : u.In (ValAt (F := F) σ c)) : u.SlopeLE σ := fun _ l => ⟨c, fun B => ValAt.mono_radius (h B) l.le⟩
namespace SlopeLE

theorem mono (h : u.SlopeLE σ) (l : σ ≤ τ) : u.SlopeLE τ := fun r k => h r (l.trans_lt k)
theorem map (h : u.SlopeLE σ) {f : T → U} {m} : (u.map f m).SlopeLE σ := fun r l => (h r l).imp fun _ h => h.map
theorem pair (h : u.SlopeLE σ) (k : v.SlopeLE σ) : (u.pair v).SlopeLE σ := fun r l =>
  let ⟨_, h⟩ := h r l; let ⟨_, k⟩ := k r l; ⟨_, in_pair (isClosed_valAt ..) fun A B => ValAt.mul (h A) (k B)⟩

theorem mul (h : x.SlopeLE σ) (k : y.SlopeLE σ) : (x * y).SlopeLE σ := (h.pair k).map
theorem inv (h : x.SlopeLE σ) : x⁻¹.SlopeLE σ := h.map

end SlopeLE
end Label

namespace Link
variable {l m n : Link (Ser (Ser F)) G} {m' : Link (Ser (Ser F)) H}

theorem EntryIdempotentsMem.slopeLE (h : m.EntryIdempotentsMem (ValAt (F := F) σ c)) : m.SlopeLE σ := fun _ l => ⟨c, h.mono fun _ v => ValAt.mono_radius v l.le⟩
theorem Poles.in_taylor {m : Link (Ser F) G} (h : m.Poles c) : (m.image taylor).EntryIdempotentsMem (ValAt (F := F) 0 (-c)) := fun a b B => ValAt.taylor (h a b B)
theorem Poles.in_C {m : Link (Ser F) G} (h : m.Poles c) : (m.image C).EntryIdempotentsMem (ValAt (F := F) 0 (-c)) := fun a b B => ValAt.C (h a b B)

namespace SlopeLE

theorem mono (h : m.SlopeLE σ) (l : σ ≤ τ) : m.SlopeLE τ := fun r k => h r (l.trans_lt k)
theorem inv (h : m.SlopeLE σ) : m⁻¹.SlopeLE σ := fun r l => (h r l).imp fun _ h => h.inv
theorem push (h : m.SlopeLE σ) (π : G →ₜ* H) : (m.push π).SlopeLE σ := fun r l => (h r l).imp fun _ h => h.push π

theorem prod (h : m.SlopeLE σ) (k : m'.SlopeLE σ) : (m.prod m').SlopeLE σ := fun r l =>
  let ⟨_, h⟩ := h r l; let ⟨_, k⟩ := k r l; ⟨_, in_prod (isClosed_valAt ..) h k fun _ p _ q => ValAt.mul p q⟩

theorem mul (h : l.SlopeLE σ) (k : m.SlopeLE σ) : (l * m).SlopeLE σ := fun r l =>
  let ⟨_, h⟩ := h r l; let ⟨_, k⟩ := k r l; ⟨_, Link.in_mul (isClosed_valAt ..) h k fun _ p _ q => ValAt.mul p q⟩

end SlopeLE

theorem slopeLE_map_iff {φ : Ser F →ₒ Ser F'} (h : Scales φ c) : (m.image (Ser.map φ)).SlopeLE σ ↔ m.SlopeLE (σ / c) := by
  have e r a : (m.image (Ser.map φ)).EntryIdempotentsMem (ValAt (F := F') r a) ↔ m.EntryIdempotentsMem (ValAt (F := F) (r / c) (a / c)) := by simp [EntryIdempotentsMem, Label.In, h.mem_valAt_iff]
  have p := h.pos
  simp only [SlopeLE, e]
  refine ⟨fun k r l => ?_, fun k r l => ?_⟩
  · obtain ⟨a, k⟩ := k (r * c) ((div_lt_iff₀ p).1 l); exact ⟨a / c, by simpa [p.ne'] using k⟩
  · obtain ⟨a, k⟩ := k (r / c) (by gcongr); exact ⟨a * c, by simpa [p.ne']⟩

end Link
end GaussianFoundations.Laurent
