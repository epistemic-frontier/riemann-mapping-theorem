${
  $d n r $.
  $d n A $.
  $d n H $.
  $d n X $.
  $d r A $.
  $d r H $.
  $d r n $.
  rmanevf.1 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmanevf.2 $e |- ( ph -> X e. A ) $.
  $( Evaluation at a fixed source point gives a complex sequence. $)
  rmanevf $p |- ( ph -> ( n e. NN |-> ( ( H ` n ) ` X ) ) : NN --> CC ) $=
    wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co crab cH wf cX cA wcel cn cc vn cn cX vn
      cv cH cfv cfv cmpt wf rmanevf.1 rmanevf.2 cn cc0 vr cv cfv cc0 wceq cA
      cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap
      co crab cH wf cX cA wcel wa vn cn cX vn cv cH cfv cfv cc cn cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co crab cH wf cX cA wcel wa vn cv cn wcel wa cA vn cv cH
      cfv cX vr cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co crab cH wf cX cA wcel wa cn cc0
      vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab vn cv cH cn cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      crab cH wf cX cA wcel simpl ffvelcdmda cn cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      crab cH wf cX cA wcel wa cX cA wcel vn cv cn wcel cn cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab cH wf cX cA wcel simpr adantr rmexnormcn fmpttd syl2anc
      $.
$}

${
  $d n r y $.
  $d n H $.
  $d n A $.
  $d n X $.
  $d r A $.
  $d r H $.
  $d y ph $.
  $d y A $.
  $d y H $.
  $d y X $.
  $d y F $.
  rmanclval.1 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmanclval.2 $e |- ( ph -> X e. A ) $.
  rmanclval.3 $e |- ( ph -> ( n e. NN |-> ( ( H ` n ) ` X ) ) ~~> ( F ` X ) )
    $.
  $( Pointwise limits of normalized disk maps have modulus at most one. $)
  rmanclval $p |- ( ph -> ( abs ` ( F ` X ) ) <_ 1 ) $=
    wph cX cF cfv cabs cfv c1 vy cabs vn cn cX vn cv cH cfv cfv cmpt ccom c1
      cn nnuz c1 cz wcel wph 1z a1i wph 1red wph cc cr cX cF cfv cabs vn cn cX
      vn cv cH cfv cfv cmpt c1 cn nnuz c1 cz wcel wph 1z a1i cabs cc cr ccncf
      co wcel wph abscncf a1i wph cA vn cH cX vr rmanclval.1 rmanclval.2
      rmanevf rmanclval.3 wph vn cn cX vn cv cH cfv cfv cmpt cX cF cfv cli wbr
      cX cF cfv cc wcel rmanclval.3 cX cF cfv vn cn cX vn cv cH cfv cfv cmpt
      climcl syl climcncf wph vy cv cn wcel wa vy cv cabs vn cn cX vn cv cH
      cfv cfv cmpt ccom cfv vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cabs cfv
      cr wph vy cv cn wcel wa cn cc vy cv cabs vn cn cX vn cv cH cfv cfv cmpt
      wph cn cc vn cn cX vn cv cH cfv cfv cmpt wf vy cv cn wcel wph cA vn cH
      cX vr rmanclval.1 rmanclval.2 rmanevf adantr wph vy cv cn wcel simpr
      fvco3d wph vy cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv wph
      vy cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cc wcel vy cv
      vn cn cX vn cv cH cfv cfv cmpt cfv cabs cfv c1 clt wbr wph vy cv cn wcel
      wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cc0 c1 cabs cmin ccom cbl
      cfv co wcel vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cc wcel vy cv vn cn
      cX vn cv cH cfv cfv cmpt cfv cabs cfv c1 clt wbr wa wph vy cv cn wcel wa
      vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cX vy cv cH cfv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wph vy cv cn wcel wa vn vy cv cX vn cv cH cfv cfv
      cX vy cv cH cfv cfv cn vn cn cX vn cv cH cfv cfv cmpt cvv vn cn cX vn cv
      cH cfv cfv cmpt eqid vn cv vy cv wceq cX vn cv cH cfv vy cv cH cfv vn cv
      vy cv cH fveq2 fveq1d wph vy cv cn wcel simpr cX vy cv cH cfv cfv cvv
      wcel wph vy cv cn wcel wa cX vy cv cH cfv fvex a1i fvmptd3 wph vy cv cn
      wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co cX vy cv cH cfv wph vy cv cn
      wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co vy cv cH cfv wph vy cv cn
      wcel wa vy cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 vy cv cH cfv cfv cc0 wceq cA cc vy cv cH cfv cdv co cdm wss wa wph
      vy cv cn wcel wa vy cv cH cfv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel vy
      cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vy cv cH
      cfv cfv cc0 wceq cA cc vy cv cH cfv cdv co cdm wss wa wa wph cn cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab vy cv cH rmanclval.1 ffvelcdmda cA vy cv cH
      cfv vr rmexnormel sylib simpld elmaprd wph cX cA wcel vy cv cn wcel
      rmanclval.2 adantr ffvelcdmd eqeltrd vy cv vn cn cX vn cv cH cfv cfv
      cmpt cfv rmdkbel sylib simpld abscld eqeltrd wph vy cv cn wcel wa vy cv
      cabs vn cn cX vn cv cH cfv cfv cmpt ccom cfv vy cv vn cn cX vn cv cH cfv
      cfv cmpt cfv cabs cfv c1 cle wph vy cv cn wcel wa cn cc vy cv cabs vn cn
      cX vn cv cH cfv cfv cmpt wph cn cc vn cn cX vn cv cH cfv cfv cmpt wf vy
      cv cn wcel wph cA vn cH cX vr rmanclval.1 rmanclval.2 rmanevf adantr wph
      vy cv cn wcel simpr fvco3d wph vy cv cn wcel wa vy cv vn cn cX vn cv cH
      cfv cfv cmpt cfv cabs cfv c1 wph vy cv cn wcel wa vy cv vn cn cX vn cv
      cH cfv cfv cmpt cfv wph vy cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv
      cmpt cfv cc wcel vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cabs cfv c1
      clt wbr wph vy cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv
      cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv vn cn cX vn cv cH cfv cfv
      cmpt cfv cc wcel vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cabs cfv c1
      clt wbr wa wph vy cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv
      cX vy cv cH cfv cfv cc0 c1 cabs cmin ccom cbl cfv co wph vy cv cn wcel
      wa vn vy cv cX vn cv cH cfv cfv cX vy cv cH cfv cfv cn vn cn cX vn cv cH
      cfv cfv cmpt cvv vn cn cX vn cv cH cfv cfv cmpt eqid vn cv vy cv wceq cX
      vn cv cH cfv vy cv cH cfv vn cv vy cv cH fveq2 fveq1d wph vy cv cn wcel
      simpr cX vy cv cH cfv cfv cvv wcel wph vy cv cn wcel wa cX vy cv cH cfv
      fvex a1i fvmptd3 wph vy cv cn wcel wa cA cc0 c1 cabs cmin ccom cbl cfv
      co cX vy cv cH cfv wph vy cv cn wcel wa cA cc0 c1 cabs cmin ccom cbl cfv
      co vy cv cH cfv wph vy cv cn wcel wa vy cv cH cfv cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co wcel cc0 vy cv cH cfv cfv cc0 wceq cA cc vy cv cH
      cfv cdv co cdm wss wa wph vy cv cn wcel wa vy cv cH cfv cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co crab wcel vy cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co wcel cc0 vy cv cH cfv cfv cc0 wceq cA cc vy cv cH cfv cdv co cdm
      wss wa wa wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vy cv cH rmanclval.1
      ffvelcdmda cA vy cv cH cfv vr rmexnormel sylib simpld elmaprd wph cX cA
      wcel vy cv cn wcel rmanclval.2 adantr ffvelcdmd eqeltrd vy cv vn cn cX
      vn cv cH cfv cfv cmpt cfv rmdkbel sylib simpld abscld wph vy cv cn wcel
      wa 1red wph vy cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cc
      wcel vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cabs cfv c1 clt wbr wph vy
      cv cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cc wcel vy
      cv vn cn cX vn cv cH cfv cfv cmpt cfv cabs cfv c1 clt wbr wa wph vy cv
      cn wcel wa vy cv vn cn cX vn cv cH cfv cfv cmpt cfv cX vy cv cH cfv cfv
      cc0 c1 cabs cmin ccom cbl cfv co wph vy cv cn wcel wa vn vy cv cX vn cv
      cH cfv cfv cX vy cv cH cfv cfv cn vn cn cX vn cv cH cfv cfv cmpt cvv vn
      cn cX vn cv cH cfv cfv cmpt eqid vn cv vy cv wceq cX vn cv cH cfv vy cv
      cH cfv vn cv vy cv cH fveq2 fveq1d wph vy cv cn wcel simpr cX vy cv cH
      cfv cfv cvv wcel wph vy cv cn wcel wa cX vy cv cH cfv fvex a1i fvmptd3
      wph vy cv cn wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co cX vy cv cH cfv
      wph vy cv cn wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co vy cv cH cfv
      wph vy cv cn wcel wa vy cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co wcel cc0 vy cv cH cfv cfv cc0 wceq cA cc vy cv cH cfv cdv co cdm
      wss wa wph vy cv cn wcel wa vy cv cH cfv cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel vy cv cH cfv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0
      vy cv cH cfv cfv cc0 wceq cA cc vy cv cH cfv cdv co cdm wss wa wa wph cn
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab vy cv cH rmanclval.1 ffvelcdmda cA vy cv
      cH cfv vr rmexnormel sylib simpld elmaprd wph cX cA wcel vy cv cn wcel
      rmanclval.2 adantr ffvelcdmd eqeltrd vy cv vn cn cX vn cv cH cfv cfv
      cmpt cfv rmdkbel sylib simprd ltled eqbrtrd climlec3 $.
$}

${
  $d n r j x $.
  $d n H $.
  $d n A $.
  $d n F $.
  $d r H $.
  $d r A $.
  $d r F $.
  $d j H $.
  $d j A $.
  $d j F $.
  $d x H $.
  $d x A $.
  $d x F $.
  $d x ph $.
  rmanclosed.1 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmanclosed.2 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( H ` n ) ` j ) ) ~~> (
    F ` j ) ) $.
  $( Every pointwise limit of normalized disk maps takes values in the closed
    disk. $)
  rmanclosed $p |- ( ph -> A. j e. A ( abs ` ( F ` j ) ) <_ 1 ) $=
    wph vx cv cF cfv cabs cfv c1 cle wbr vx cA wral vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral wph vx cv cF cfv cabs cfv c1 cle wbr vx cA wph vx cv
      cA wcel wa cA vn cF cH vx cv vr wph cn cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      cH wf vx cv cA wcel rmanclosed.1 adantr wph vx cv cA wcel simpr wph vx
      cv cA wcel wa vn cn vj cv vn cv cH cfv cfv cmpt vj cv cF cfv cli wbr vn
      cn vx cv vn cv cH cfv cfv cmpt vx cv cF cfv cli wbr vj cA vx cv vj cv vx
      cv wceq vn cn vj cv vn cv cH cfv cfv cmpt vn cn vx cv vn cv cH cfv cfv
      cmpt vj cv cF cfv vx cv cF cfv cli vj cv vx cv wceq vn cn vj cv vn cv cH
      cfv cfv vx cv vn cv cH cfv cfv vj cv vx cv vn cv cH cfv fveq2 mpteq2dv
      vj cv vx cv cF fveq2 breq12d wph vn cn vj cv vn cv cH cfv cfv cmpt vj cv
      cF cfv cli wbr vj cA wral vx cv cA wcel rmanclosed.2 adantr wph vx cv cA
      wcel simpr rspcdva rmanclval ralrimiva vx cv cF cfv cabs cfv c1 cle wbr
      vj cv cF cfv cabs cfv c1 cle wbr vx vj cA vx cv vj cv wceq vx cv cF cfv
      cabs cfv vj cv cF cfv cabs cfv c1 cle vx cv vj cv wceq vx cv cF cfv vj
      cv cF cfv cabs vx cv vj cv cF fveq2 fveq2d breq1d cbvralv sylib $.
$}

${
  $d y ph $.
  $d y G $.
  $d y Z $.
  rmanpowlim.1 $e |- ( ph -> Z e. CC ) $.
  rmanpowlim.2 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  rmanpowlim.3 $e |- ( ph -> G e. _V ) $.
  rmanpowlim.4 $e |- ( ( ph /\ y e. NN ) -> ( G ` y ) = ( ( 1 / 2 ) x. ( Z ^ y
    ) ) ) $.
  $( For modulus strictly below one the half-scaled power sequence converges
    to zero. $)
  rmanpowlim $p |- ( ph -> G ~~> 0 ) $=
    wph cZ cabs cfv vy cG c1 cvv cn nnuz rmanpowlim.3 c1 cz wcel wph 1z a1i
      wph cZ rmanpowlim.1 abscld wph cZ cabs cfv cabs cfv cZ cabs cfv c1 clt
      wph cZ cabs cfv wph cZ rmanpowlim.1 abscld wph cZ rmanpowlim.1 absge0d
      absidd rmanpowlim.2 eqbrtrd wph vy cv cn wcel wa vy cv cG cfv c1 c2 cdiv
      co cZ vy cv cexp co cmul co cc rmanpowlim.4 wph vy cv cn wcel wa vy cv
      cZ wph cZ cc wcel vy cv cn wcel rmanpowlim.1 adantr wph vy cv cn wcel
      simpr rmanpowc eqeltrd wph vy cv cn wcel wa vy cv cG cfv cabs cfv c1 c2
      cdiv co cZ cabs cfv vy cv cexp co cmul co cZ cabs cfv vy cv cexp co cle
      wph vy cv cn wcel wa vy cv cG cfv cabs cfv c1 c2 cdiv co cZ vy cv cexp
      co cmul co cabs cfv c1 c2 cdiv co cZ cabs cfv vy cv cexp co cmul co wph
      vy cv cn wcel wa vy cv cG cfv c1 c2 cdiv co cZ vy cv cexp co cmul co
      cabs rmanpowlim.4 fveq2d wph vy cv cn wcel wa vy cv cZ wph cZ cc wcel vy
      cv cn wcel rmanpowlim.1 adantr wph vy cv cn wcel simpr rmanpowa eqtrd
      wph vy cv cn wcel wa c1 c2 cdiv co cZ cabs cfv vy cv cexp co cmul co c1
      cZ cabs cfv vy cv cexp co cmul co cZ cabs cfv vy cv cexp co cle wph vy
      cv cn wcel wa c1 c2 cdiv co c1 cZ cabs cfv vy cv cexp co c1 c2 cdiv co
      cr wcel wph vy cv cn wcel wa halfre a1i wph vy cv cn wcel wa 1red wph vy
      cv cn wcel wa cZ cabs cfv vy cv wph vy cv cn wcel wa cZ wph cZ cc wcel
      vy cv cn wcel rmanpowlim.1 adantr abscld wph vy cv cn wcel wa vy cv wph
      vy cv cn wcel simpr nnnn0d reexpcld wph vy cv cn wcel wa cZ cabs cfv vy
      cv wph vy cv cn wcel wa cZ wph cZ cc wcel vy cv cn wcel rmanpowlim.1
      adantr abscld wph vy cv cn wcel wa vy cv wph vy cv cn wcel simpr nnnn0d
      wph vy cv cn wcel wa cZ wph cZ cc wcel vy cv cn wcel rmanpowlim.1 adantr
      absge0d expge0d wph vy cv cn wcel wa c1 c2 cdiv co c1 c1 c2 cdiv co cr
      wcel wph vy cv cn wcel wa halfre a1i wph vy cv cn wcel wa 1red c1 c2
      cdiv co c1 clt wbr wph vy cv cn wcel wa halflt1 a1i ltled lemul1ad wph
      vy cv cn wcel wa cZ cabs cfv vy cv cexp co wph vy cv cn wcel wa cZ cabs
      cfv vy cv cexp co wph vy cv cn wcel wa cZ cabs cfv vy cv wph vy cv cn
      wcel wa cZ wph cZ cc wcel vy cv cn wcel rmanpowlim.1 adantr abscld wph
      vy cv cn wcel wa vy cv wph vy cv cn wcel simpr nnnn0d reexpcld recnd
      mullidd breqtrd eqbrtrd explecnv $.
$}
