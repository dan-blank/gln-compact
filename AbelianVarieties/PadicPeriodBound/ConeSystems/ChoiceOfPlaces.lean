import AbelianVarieties.PadicPeriodBound.ConeSystems.LetterStatements
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.ThinSets
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Selection
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Unramified

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N

theorem Plc.wt_nonneg {L : Type} [Field L] [NumberField L] (v : Plc L) : 0 ≤ v.wt :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
theorem Plc.inj {L : Type} [Field L] : Function.Injective (Plc.I (L := L))
  | ⟨p, I, a, b, _⟩, ⟨q, _, _, b', _⟩, rfl => by
    obtain rfl : p = q := Subtype.ext (prime_uniq a.ne_top p.2 q.2 b b')
    rfl

theorem cone_selection : ConeSelectionStatement := by
  intro b F H Q hH hQ h
  obtain ⟨S, hS, hc, hs⟩ := mem_countableGenerate_iff.1 h
  have : ∀ j, Nonempty (Plc (F.L j)) := fun j => let ⟨p, I, a, b, c, d⟩ := exists_unr (F.L j); ⟨⟨⟨p, a⟩, I, b, c, d⟩⟩
  obtain ⟨u, hu⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have k : ∀ i, ∃ f, Light b H f ∧ u i = {v : Win F | Tendsto (fun j => f j (v j)) b.U (𝓝 0)} := fun i => by
    rcases (hu ▸ Set.mem_range_self i : u i ∈ insert Set.univ S) with e | e
    · exact ⟨fun _ _ => 0, ⟨fun _ _ => le_rfl, 0, .of_forall fun _ _ => by simp⟩, e.trans (by ext; simp)⟩
    · exact hS e
  choose f hf e using k
  obtain ⟨v, a, c⟩ := pick b.U b.le (fun j => Plc (F.L j)) (fun _ v => v.wt) (fun _ v => v.wt_nonneg) H hH f (fun i => (hf i).1) (fun i => (hf i).2) Q hQ
  refine hs (a := v) (fun s m => ?_) c
  obtain ⟨i, rfl⟩ : s ∈ Set.range u := hu ▸ Set.mem_insert_of_mem _ m
  rw [e]; exact a i

end PeriodBoundConeSystems
