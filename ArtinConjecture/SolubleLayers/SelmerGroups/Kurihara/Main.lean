import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A' B B' ι κ : Type} [CommRing A] [CommRing A'] [CommRing B]
  [CommRing B'] {S S' T U : Set (Place p)} {θ : System K.toSubgroup A} {Q : ι → Marked p}
  {f : Iwasawa A (Cl K.toSubgroup S) →+* B}

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D D' : Finset ι → B}

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_add (i : ι) : (Q i).w ∈ S ∪ ⋃ i, (Q i).w.prime K :=
  .inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)

theorem IsKurihara.map (h : θ.IsKurihara S Q f D) (g : B →+* B') :
    θ.IsKurihara S Q (g.comp f) fun J => g (D J) := fun T k hT hQ => by
  simpa only [map_mul, map_prod, RingHom.comp_apply, RingHom.comp_assoc] using (h T k hT hQ).map g

theorem IsKurihara.level (h : θ.IsKurihara S Q f D) (hS : IsLevel K S) (hS' : IsLevel K S') (k : S ⊆ S')
    (hQ : ∀ i, (Q i).w ∉ S') :
    θ.IsKurihara S' Q (f.comp (lower K A k).toRingHom) fun J => f (θ.eul S (S' \ S)) * D J := fun T l hT hQT => by
  have hZ := hT.toIsPrimeSet.diff (hS'.union (isPrimeSet_iUnion fun i => (Q i).w)).stable
  have d : Disjoint S' (⋃ i, (Q i).w.prime K) := Set.disjoint_iUnion_right.2 fun i => disjoint_prime hS'.stable (hQ i)
  have e : T \ (S ∪ ⋃ i, (Q i).w.prime K) = T \ (S' ∪ ⋃ i, (Q i).w.prime K) ∪ S' \ S := by
    generalize (⋃ i, (Q i).w.prime K) = Z at d; clear * - k l d; tauto_set
  convert h T (k.trans l) hT hQT using 1
  · exact RingHom.ext fun r => by simp
  · funext J
    rw [e, θ.eul_union hZ (hS'.toIsPrimeSet.diff hS.stable) (Set.disjoint_left.2 fun _ a b => a.2 (.inl b.1))]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, θ.lower_eul k hZ, lower_cofactor, map_mul]
    ring

variable [PComplete p A]

end ArtinSoluble.System
