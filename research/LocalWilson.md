# Local Wilson lift

The research entry point is `research.LocalWilsonModularity` in the Wilson build workspace. The declarations are in `Foundations.Logic.Survival.ExactWilson.Local`. The source-level comparison in `SpinHistoryComparison` remains available for the original population.

## What the local observer reads

`Observer` specifies one directive sequence, decoder axis, seed, hidden point and convex observation domain for a four-letter Adelic family. `frame_law` uses `HistorySupport.strict_chart`. The spatial quotient removes the Perron direction, and `space_contracts` proves that the three spatial coordinates tend to zero under refinement at a fixed port. `local_tick` gives the exact scaling of the time coordinate by β. At depth k the local time is βᵏ times the port's receiver date. `endpoints_distinct` separates arrival and consumption on delayed edges. Tight edges have no extra delay.

The Wilson law and the decoded observer are separate inputs. The coupling used here associates the response at row (b,b+j) and offset r with the edge numbered b+r+j of that observer's decoded walk. `response_index` proves the index agrees with the Wilson exit lookup. This is a modeling choice about how to associate the two histories. No identification of their probability measures is assumed.

The incoming term becomes available at arrival. A scheduled Hecke insertion can contribute once the receiver lies in the forward cone of consumption. Each record keeps the ordered double-coset representatives, with an absent insertion retaining the preceding reading. `response_sum` and `total` prove the sum over visible records equals the ordered expansion built with the source Hecke operators. The common translation level uses the Wilson steps followed by the scheduled operators. The eigenvalue tests use the Hecke operators at that common level, including their own coset counts.

## What survives

`histories` applies complete finite survival to the receiver's records. `keep_value` preserves the adelic function under an idle extension. `keep_thread` transports a realized eigenvalue thread to a later observation at a fixed translation level.

`shared_window` includes all births, offsets and tested interactions of a finite prefix. `observer_history` uses nested convex extensions of a domain containing the seed. It preserves every earlier consumption date and the same hidden point. A single sufficiently deep chart works for every finite prefix. The cutoff for the arithmetic equations can still depend on the chosen finite population. `Spectrum` applies complete finite survival to the corrected carrier of nonzero sections. The positive branch includes one simultaneous section, the common quotient generator and agreement for all available coefficient frames and all good-place slots. The zero branch retains the first empty precision. Survival of records and survival of an eigenvalue packet are separate conclusions.

At a class-changing spin operator T with required value c, `companion_action` computes T f as the refined coset count times a nonzero companion with disjoint support. `mixed_signal` constructs z = T f + c f. The equation T z = c z holds wherever T f is nonzero. `return_support` confines the second spin action to the incoming component. `outer_equation` proves the spin equation at every argument outside that component. Globally its residual equals T² f − c² f. The two components alone do not prove that residual vanishes, simultaneous matching of the other tests, or cuspidal modularity.

## Return test on a nested history

The entry point `research.WilsonSquare` checks the proposed identity for the incoming translates above. The declarations are in `Foundations.Logic.Survival.ExactWilson.Local.ReturnTest`.

- `arbitrarily_late` fixes an initial Wilson depth bound and a lower bound on the prime and schedule index. It finds a fresh odd prime congruent to 3 modulo 4 and two occurrences of its spin operator in the original schedule. Beyond the second occurrence, every incoming slot in the covered depths fails the scalar return test. This holds along the nested receiver windows and uses the same refined level for both actions.
- `observer_return` additionally uses the scalar target's `allComparisons` and `commonSpin` conclusions to select a distinguishing place with nonzero prescribed spin value.
- `double_action` computes the result for a translated theta function with finite translation W. At argument g the result is N² times the theta reading at g(1,s²)(1,W), where N counts the refined sheets and s is the spin element. A scalar return would identify the theta values at the base point and at a shift by 4 divided by the prime. The strict theta period test excludes this identification.
- `incoming_difference` locates the discrepancy inside the original multiplier component. `test_pair` proves that the carrier on the span of f and Tf has a first empty level between 1 and j+1 inclusive for a test at index j. All its stable images are empty. `pair_exact_gap` computes the vanishing fixed mode and full probe rank on this span.

The full Wilson population contains additional translates. These results leave simultaneous matching on that larger space and the cuspidal modularity theorem open.
