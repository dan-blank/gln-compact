import AnabelianGeometry.CoveringTowers.Profinite.Limit


namespace MainClauses.AnabelianReciprocity.Tower

theorem limitTheorem : LimitTheorem := fun _ _ _ _ =>
  ⟨Extension.exists_chain, fun C => ⟨C.limit, C.limitCone, fun _ => Chain.Cone.exists_equiv⟩⟩

end MainClauses.AnabelianReciprocity.Tower
