${
  rmblmid.1 $e |- ( ph -> X e. RR ) $.
  rmblmid.2 $e |- ( ph -> R e. RR+ ) $.
  $( The second half of an edge ends at its original endpoint. $)
  rmblend $p |- ( ph -> ( ( X + ( R / 2 ) ) + ( R / 2 ) ) = ( X + R ) ) $=
    wph cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cX cR c2 cdiv co cR
      c2 cdiv co caddc co caddc co cX cR caddc co wph cX cR c2 cdiv co cR c2
      cdiv co wph cX rmblmid.1 recnd wph cR c2 cdiv co wph cR c2 rmblmid.2 c2
      crp wcel wph 2rp a1i rpdivcld rpcnd wph cR c2 cdiv co wph cR c2
      rmblmid.2 c2 crp wcel wph 2rp a1i rpdivcld rpcnd addassd wph cR c2 cdiv
      co cR c2 cdiv co caddc co cR cX caddc wph cR wph cR rmblmid.2 rpcnd
      2halvesd oveq2d eqtrd $.
  $( The coordinate of the midpoint is real. $)
  rmblmid $p |- ( ph -> ( X + ( R / 2 ) ) e. RR ) $=
    wph cX cR c2 cdiv co rmblmid.1 wph cR c2 cdiv co wph cR c2 rmblmid.2 c2
      crp wcel wph 2rp a1i rpdivcld rpred readdcld $.
  $( The midpoint belongs to the full closed interval. $)
  rmblmidin $p |- ( ph -> ( X + ( R / 2 ) ) e. ( X [,] ( X + R ) ) ) $=
    wph cX cR c2 cdiv co caddc co cX cX cR caddc co cicc co wcel cX cR c2 cdiv
      co caddc co cr wcel cX cX cR c2 cdiv co caddc co cle wbr cX cR c2 cdiv
      co caddc co cX cR caddc co cle wbr w3a wph cX cR c2 cdiv co caddc co cr
      wcel cX cX cR c2 cdiv co caddc co cle wbr cX cR c2 cdiv co caddc co cX
      cR caddc co cle wbr wph cX cR c2 cdiv co rmblmid.1 wph cR c2 cdiv co wph
      cR c2 rmblmid.2 c2 crp wcel wph 2rp a1i rpdivcld rpred readdcld wph cc0
      cR c2 cdiv co cle wbr cX cX cR c2 cdiv co caddc co cle wbr wph cR c2
      cdiv co wph cR c2 rmblmid.2 c2 crp wcel wph 2rp a1i rpdivcld rpge0d wph
      cX cR c2 cdiv co rmblmid.1 wph cR c2 cdiv co wph cR c2 rmblmid.2 c2 crp
      wcel wph 2rp a1i rpdivcld rpred addge01d mpbid wph cX cR c2 cdiv co
      caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cX cR caddc co
      cle wph cc0 cR c2 cdiv co cle wbr cX cR c2 cdiv co caddc co cX cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cle wbr wph cR c2 cdiv co wph cR
      c2 rmblmid.2 c2 crp wcel wph 2rp a1i rpdivcld rpge0d wph cX cR c2 cdiv
      co caddc co cR c2 cdiv co wph cX cR c2 cdiv co rmblmid.1 wph cR c2 cdiv
      co wph cR c2 rmblmid.2 c2 crp wcel wph 2rp a1i rpdivcld rpred readdcld
      wph cR c2 cdiv co wph cR c2 rmblmid.2 c2 crp wcel wph 2rp a1i rpdivcld
      rpred addge01d mpbid wph cR cX rmblmid.1 rmblmid.2 rmblend breqtrd 3jca
      wph cX cr wcel cX cR caddc co cr wcel cX cR c2 cdiv co caddc co cX cX cR
      caddc co cicc co wcel cX cR c2 cdiv co caddc co cr wcel cX cX cR c2 cdiv
      co caddc co cle wbr cX cR c2 cdiv co caddc co cX cR caddc co cle wbr w3a
      wb rmblmid.1 wph cX cR rmblmid.1 wph cR rmblmid.2 rpred readdcld cX cX
      cR caddc co cX cR c2 cdiv co caddc co elicc2 syl2anc mpbird $.
$}

${
  $d t X $.
  $d t R $.
  $d t ph $.
  rmblcut.1 $e |- ( ph -> X e. RR ) $.
  rmblcut.2 $e |- ( ph -> R e. RR+ ) $.
  rmblcut.3 $e |- ( ph -> ( t e. ( X [,] ( X + ( R / 2 ) ) ) |-> ( F ` Z ) )
    e. L^1 ) $.
  rmblcut.4 $e |- ( ph -> ( t e. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) +
    ( R / 2 ) ) ) |-> ( F ` Z ) ) e. L^1 ) $.
  $( An integral over a closed interval is the sum of the two half-length
    integrals, in the coordinates of the two child squares. $)
  rmblcut $p |- ( ph -> S. ( X [,] ( X + R ) ) ( F ` Z ) _d t = ( S. ( X [,] (
    X + ( R / 2 ) ) ) ( F ` Z ) _d t + S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R
    / 2 ) ) + ( R / 2 ) ) ) ( F ` Z ) _d t ) ) $=
    wph vt cX cX cR caddc co cicc co cZ cF cfv citg vt cX cX cR c2 cdiv co
      caddc co cicc co cZ cF cfv citg vt cX cR c2 cdiv co caddc co cX cR caddc
      co cicc co cZ cF cfv citg caddc co vt cX cX cR c2 cdiv co caddc co cicc
      co cZ cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co
      cR c2 cdiv co caddc co cicc co cZ cF cfv citg caddc co wph vt cX cX cR
      c2 cdiv co caddc co cX cR caddc co cZ cF cfv cvv rmblcut.1 wph cX cR
      rmblcut.1 wph cR rmblcut.2 rpred readdcld wph cR cX rmblcut.1 rmblcut.2
      rmblmidin wph vt cv cX cX cR caddc co cicc co wcel wa cZ cF fvexd
      rmblcut.3 wph vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR
      c2 cdiv co caddc co cicc co cZ cF cfv cmpt vt cX cR c2 cdiv co caddc co
      cX cR caddc co cicc co cZ cF cfv cmpt cibl wph vt cX cR c2 cdiv co caddc
      co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2
      cdiv co caddc co cX cR caddc co cicc co cZ cF cfv wph cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cX cR caddc co cX cR c2 cdiv co caddc co
      cicc wph cR cX rmblcut.1 rmblcut.2 rmblend oveq2d mpteq1d rmblcut.4
      eqeltrrd itgspliticc wph vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co cZ cF cfv citg vt cX cR c2 cdiv
      co caddc co cX cR caddc co cicc co cZ cF cfv citg vt cX cX cR c2 cdiv co
      caddc co cicc co cZ cF cfv citg caddc wph vt cX cR c2 cdiv co caddc co
      cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv
      co caddc co cX cR caddc co cicc co cZ cF cfv wph cX cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cX cR caddc co cX cR c2 cdiv co caddc co cicc
      wph cR cX rmblcut.1 rmblcut.2 rmblend oveq2d itgeq1d oveq2d eqtr4d $.
$}

${
  $d t A $.
  $d t B $.
  $( A change to an equal fixed coordinate preserves this edge integral. $)
  rmblheq $p |- ( A = B -> S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. A ) ) )
    _d t = S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. B ) ) ) _d t ) $=
    cA cB wceq vt cX cX cR caddc co cicc co vt cv ci cA cmul co caddc co cF
      cfv vt cv ci cB cmul co caddc co cF cfv cA cB wceq vt cv ci cA cmul co
      caddc co vt cv ci cB cmul co caddc co cF cA cB wceq ci cA cmul co ci cB
      cmul co vt cv caddc cA cB ci cmul oveq2 oveq2d fveq2d itgeq2sdv $.
  $( A change to an equal fixed coordinate preserves this edge integral. $)
  rmblveq $p |- ( A = B -> S. ( Y [,] ( Y + R ) ) ( F ` ( A + ( _i x. t ) ) )
    _d t = S. ( Y [,] ( Y + R ) ) ( F ` ( B + ( _i x. t ) ) ) _d t ) $=
    cA cB wceq vt cY cY cR caddc co cicc co cA ci vt cv cmul co caddc co cF
      cfv cB ci vt cv cmul co caddc co cF cfv cA cB wceq cA ci vt cv cmul co
      caddc co cB ci vt cv cmul co caddc co cF cA cB ci vt cv cmul co caddc
      oveq1 fveq2d itgeq2sdv $.
$}

${
  rmbloreq.1 $e |- ( ph -> A = E ) $.
  rmbloreq.2 $e |- ( ph -> B = F ) $.
  rmbloreq.3 $e |- ( ph -> C = G ) $.
  rmbloreq.4 $e |- ( ph -> D = H ) $.
  $( Equal edge integrals give equal oriented sums. $)
  rmbloreq $p |- ( ph -> ( ( A - B ) + ( _i x. ( C - D ) ) ) = ( ( E - F ) + (
    _i x. ( G - H ) ) ) ) $=
    wph cA cB cmin co cE cF cmin co ci cC cD cmin co cmul co ci cG cH cmin co
      cmul co caddc wph cA cE cB cF cmin rmbloreq.1 rmbloreq.2 oveq12d wph cC
      cD cmin co cG cH cmin co ci cmul wph cC cG cD cH cmin rmbloreq.3
      rmbloreq.4 oveq12d oveq2d oveq12d $.
$}
