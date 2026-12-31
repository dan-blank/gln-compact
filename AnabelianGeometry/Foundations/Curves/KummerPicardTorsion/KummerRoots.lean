import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.GeometricGroupAutomorphisms
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Kummer

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_root_of_closureConstantField_le {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]
    (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L) (n : ℕ) (hn : 1 ≤ n) (hpn : ¬ p ∣ n) :
    ∃ ζ : Cl K, IsPrimitiveRoot ζ n ∧ ζ ∈ L := by
  have : NeZero (n : Cl K) := ⟨by rw [Ne, CharP.cast_eq_zero_iff (Cl K) p]; exact hpn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cl K) n
  refine ⟨ζ, hζ, hL (Subfield.subset_closure ?_)⟩
  have hco : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpn
  refine ⟨n.totient, Nat.totient_pos.mpr (by omega), ?_⟩
  have hm : p ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hco
  rw [pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, hm, ← pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, pow_one]


end G
end PadicSections

end
