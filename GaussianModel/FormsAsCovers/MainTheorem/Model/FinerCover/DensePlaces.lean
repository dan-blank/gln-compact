import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.TotalSpace
import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.SmallMultiples
import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.InducedModels

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model Filter Topology NumberField Finer
open GaussianFoundations (Lin World)
open Twin (π)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S)

namespace Total

@[ext] structure Seen where
  val : T.P
  ne_zero : (T.place val).1.val ≠ 0

@[ext] structure SeenTwin where
  val : Twin T.under
  ne_zero (i : Fin 2) : (T.place (π i val)).1.val ≠ 0

instance : Nonempty T.Seen := not_isEmpty_iff.1 fun no => by
  obtain ⟨Q, q, big, -⟩ := T.sized_joint
  have z (p) : Q ((Over.val (T.place p)).comp (.inl ..)) = 0 := by
    rw [show (Over.val (T.place p)).comp (.inl ..) = 0 from not_not.1 fun k => no.elim ⟨p, by simpa [Over.val] using k⟩, q.toric.map_zero]
  have := T.places.computes (j := 2 * frank n) fun _ => (q.comp (.inl (Joint n) (ℕ →₀ ℝ))).toric
  simp only [z, Fin.prod_const, ← Pi.zero_def, map_zero, zero_pow (Nat.mul_pos two_pos (fieldRank_pos n)).ne'] at this
  exact big.ne (this.trans (by rw [Numbers.comap_num T.count.numbers, map_pow (Chow.map _), Chow.map_of _ q.toric]))

instance : Nonempty T.SeenTwin := let ⟨p⟩ : Nonempty T.Seen := inferInstance; ⟨Twin.diag _ p.1, fun _ => p.2⟩

instance : Divisors T.Seen := induced Seen.val

instance : Divisors T.SeenTwin := induced SeenTwin.val

instance : SMul (Special n) T.Seen := ⟨fun g p => ⟨g • p.1, fun z => p.2 <| AddMonoidHom.ext fun φ => by
  have := DFunLike.congr_fun (val_shift g⁻¹ (T.place (g • p.1))) (φ, 0)
  rw [← T.moves.eq, inv_smul_smul] at this
  simpa [Over.val, FormsAsCovers.Cover.Model.move, z] using this⟩⟩

instance : MulAction (Special n) T.Seen := Function.Injective.mulAction Seen.val (fun _ _ => Seen.ext) fun _ _ => rfl

variable {T}

def SeenTwin.at' (i : Fin 2) (x : T.SeenTwin) : T.Seen := ⟨π i x.1, x.2 i⟩

end Total
end FormsAsCovers.Summit
