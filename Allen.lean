module

public import Allen.FiniteCounts
public import Allen.Certificate
public import Allen.Converse
public import Allen.EndpointEquivalences
public import Allen.Examples
public import Allen.ForcedEquality
public import Allen.Incidence
public import Allen.IncidenceDescent
public import Allen.MinimumLanguage
public import Allen.Quotient
public import Allen.StrictOrder
public import Allen.TenHosts

@[expose] public section

/-!
# First-order reducts of Allen's interval algebra

The main structural theorem is `Allen.core_on_ten_hosts`. The finite core
case, the pp-construction reduction from three-colouring, the endpoint
certificate and several algorithms have independent entry points. The
remaining complexity arguments are identified in the project README.
-/
