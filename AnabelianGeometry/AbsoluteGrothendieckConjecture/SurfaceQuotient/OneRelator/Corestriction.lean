import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G M : Type} [Group G] [AddCommGroup M]

theorem on_mk_eq {A C : Subgroup G} (a b : A) :
    (a : A ⧸ C.subgroupOf A) = (b : A ⧸ C.subgroupOf A) ↔ (a : G)⁻¹ * b ∈ C := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; rfl

theorem on_out_mem {A C : Subgroup G} (a : A) :
    ((Quotient.out (a : A ⧸ C.subgroupOf A) : A) : G)⁻¹ * a ∈ C :=
  (on_mk_eq _ a).1 (QuotientGroup.out_eq' _)

theorem on_q_eq {A C : Subgroup G} {q q' : A ⧸ C.subgroupOf A}
    (h : ((Quotient.out q : A) : G)⁻¹ * (Quotient.out q' : A) ∈ C) : q = q' :=
  (QuotientGroup.out_eq' q).symm.trans (((on_mk_eq _ _).2 h).trans (QuotientGroup.out_eq' q'))

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
