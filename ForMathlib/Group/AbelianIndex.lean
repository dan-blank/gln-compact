import ForMathlib.Group.IndexBound

namespace AddSubgroup

@[to_additive]
theorem _root_.Subgroup.relIndex_dvd_of_map_le {A B : Type*} [CommGroup A] [CommGroup B]
    (f : A →* B) {H K : Subgroup A} {H' K' : Subgroup B} (map_le : K.map f ≤ K')
    (comap_le : K ⊓ H'.comap f ≤ H) : H.relIndex K ∣ H'.relIndex K' :=
  calc H.relIndex K ∣ (K ⊓ H'.comap f).relIndex K := Subgroup.relIndex_dvd_of_le_left K comap_le
    _ = (H'.subgroupOf K').relIndex ((K.map f).subgroupOf K') := by
      rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_comap, Subgroup.relIndex_subgroupOf map_le]
    _ ∣ H'.relIndex K' := Subgroup.relIndex_dvd_index_of_normal _ _

end AddSubgroup

theorem AddSubgroup.relIndex_le_card_of_invariant {G X : Type*} [AddCommGroup G] [Finite X]
    {H A : AddSubgroup G} (f : A → X) (sub_mem : ∀ a b : A, f a = f b → (a - b : G) ∈ H) :
    H.relIndex A ∈ Set.Ioc 0 (Nat.card X) :=
  relIndex_mem_Icc_of_fibers f fun a b eq => neg_add_eq_sub (b : G) a ▸ sub_mem a b eq
