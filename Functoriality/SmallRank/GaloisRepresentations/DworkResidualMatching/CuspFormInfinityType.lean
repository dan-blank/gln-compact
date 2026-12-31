import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
section

open IsDedekindDomain

namespace DworkFamily

theorem T.range_rev (n : ℕ) : (Multiset.range n).map (fun k => n - 1 - k) = Multiset.range n := by
  refine (Multiset.Nodup.ext ?_ (Multiset.nodup_range n)).2 fun x => ?_
  · refine Multiset.Nodup.map_on (fun a ha b hb h => ?_) (Multiset.nodup_range n)
    have h' : n - 1 - a = n - 1 - b := h
    simp only [Multiset.mem_range] at ha hb
    omega
  · simp only [Multiset.mem_map, Multiset.mem_range]
    exact ⟨fun ⟨k, hk, e⟩ => by omega, fun h => ⟨n - 1 - x, by omega, by omega⟩⟩

theorem T.apM_one (n : ℕ) : PolarisedDeformation.apM n 1 = (Multiset.range n).map fun k : ℕ => ((n : ℂ) - 1) / 2 - k := by
  unfold PolarisedDeformation.apM
  conv_lhs => rw [← T.range_rev n]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun k hk => ?_
  have hk' : k < n := Multiset.mem_range.1 hk
  have e : ((n - 1 - k : ℕ) : ℂ) = (n : ℂ) - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  simp only [Function.comp_apply, e, Nat.cast_one, one_mul]
  ring

end DworkFamily
end
