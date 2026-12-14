${
  rmrtcost.1 $e |- ( ph -> A e. RR+ ) $.
  $( A positive lower bound on the radial deficit gives a positive cost. $)
  rmrtcost $p |- ( ph -> ( ( A ^ 2 ) / 2 ) e. RR+ ) $=
    wph cA c2 cexp co c2 wph cA c2 rmrtcost.1 c2 cz wcel wph 2z a1i rpexpcld
      c2 crp wcel wph 2rp a1i rpdivcld $.
$}

${
  rmrtlog.b $e |- ( ph -> B e. RR+ ) $.
  $( Real logarithm of the reciprocal. $)
  rmrtlogrec $p |- ( ph -> ( log ` ( 1 / B ) ) = -u ( log ` B ) ) $=
    wph c1 cB cdiv co clog cfv cc0 cB clog cfv cmin co cB clog cfv cneg wph c1
      cB cdiv co clog cfv c1 clog cfv cB clog cfv cmin co cc0 cB clog cfv cmin
      co wph c1 cB c1 crp wcel wph 1rp a1i rmrtlog.b relogdivd wph c1 clog cfv
      cc0 cB clog cfv cmin c1 clog cfv cc0 wceq wph log1 a1i oveq1d eqtrd cB
      clog cfv cneg cc0 cB clog cfv cmin co wceq wph cB clog cfv df-neg a1i
      eqtr4d $.
  $( The logarithmic deficit of the squared factor is twice that of the
    factor. $)
  rmrtlogsq $p |- ( ph -> ( log ` ( 1 / ( B ^ 2 ) ) ) = ( 2 x. ( log ` ( 1 / B
    ) ) ) ) $=
    wph c1 cB c2 cexp co cdiv co clog cfv c1 cB cdiv co clog cfv c1 cB cdiv co
      clog cfv caddc co c2 c1 cB cdiv co clog cfv cmul co wph c1 cB c2 cexp co
      cdiv co clog cfv c1 cB cdiv co c1 cB cdiv co cmul co clog cfv c1 cB cdiv
      co clog cfv c1 cB cdiv co clog cfv caddc co wph c1 cB c2 cexp co cdiv co
      c1 cB cdiv co c1 cB cdiv co cmul co clog wph c1 cB cdiv co c2 cexp co c1
      cB c2 cexp co cdiv co c1 cB cdiv co c1 cB cdiv co cmul co wph cB wph cB
      rmrtlog.b rpcnd wph cB rmrtlog.b rpne0d sqrecd wph c1 cB cdiv co wph c1
      cB cdiv co wph c1 cB c1 crp wcel wph 1rp a1i rmrtlog.b rpdivcld rpcnd
      sqvald eqtr3d fveq2d wph c1 cB cdiv co c1 cB cdiv co wph c1 cB c1 crp
      wcel wph 1rp a1i rmrtlog.b rpdivcld wph c1 cB c1 crp wcel wph 1rp a1i
      rmrtlog.b rpdivcld relogmuld eqtrd wph c1 cB cdiv co clog cfv wph c1 cB
      cdiv co clog cfv wph c1 cB cdiv co wph c1 cB c1 crp wcel wph 1rp a1i
      rmrtlog.b rpdivcld relogcld recnd 2timesd eqtr4d $.
${
  rmrtlog.c $e |- ( ph -> C e. RR+ ) $.
  rmrtlog.g $e |- ( ph -> C <_ ( 1 - ( B ^ 2 ) ) ) $.
  $( A lower bound for one minus the squared factor gives half as much
    logarithmic loss. $)
  rmrtloghalf $p |- ( ph -> ( C / 2 ) <_ ( log ` ( 1 / B ) ) ) $=
    wph cC c2 cdiv co c1 cB cdiv co clog cfv cle wbr cC c2 c1 cB cdiv co clog
      cfv cmul co cle wbr wph cC c1 cB c2 cexp co cmin co c2 c1 cB cdiv co
      clog cfv cmul co wph cC rmrtlog.c rpred wph c1 cB c2 cexp co wph 1red
      wph cB c2 cexp co wph cB c2 rmrtlog.b c2 cz wcel wph 2z a1i rpexpcld
      rpred resubcld wph c2 c1 cB cdiv co clog cfv c2 cr wcel wph 2re a1i wph
      c1 cB cdiv co wph c1 cB c1 crp wcel wph 1rp a1i rmrtlog.b rpdivcld
      relogcld remulcld rmrtlog.g wph c1 cB c2 cexp co cmin co ce cfv clog cfv
      c1 cB c2 cexp co cdiv co clog cfv c1 cB c2 cexp co cmin co c2 c1 cB cdiv
      co clog cfv cmul co cle wph c1 cB c2 cexp co cmin co ce cfv c1 cB c2
      cexp co cdiv co cle wbr c1 cB c2 cexp co cmin co ce cfv clog cfv c1 cB
      c2 cexp co cdiv co clog cfv cle wbr wph c1 cB c2 cexp co cmin co ce cfv
      c1 c1 c1 cB c2 cexp co cmin co cmin co cdiv co c1 cB c2 cexp co cdiv co
      cle wph c1 cB c2 cexp co cmin co wph c1 cB c2 cexp co wph 1red wph cB c2
      cexp co wph cB c2 rmrtlog.b c2 cz wcel wph 2z a1i rpexpcld rpred
      resubcld wph c1 cB c2 cexp co cmin co wph c1 cB c2 cexp co cmin co cC
      wph c1 cB c2 cexp co wph 1red wph cB c2 cexp co wph cB c2 rmrtlog.b c2
      cz wcel wph 2z a1i rpexpcld rpred resubcld rmrtlog.c rmrtlog.g rpgecld
      rpge0d wph c1 cB c2 cexp co wph 1red wph cB c2 rmrtlog.b c2 cz wcel wph
      2z a1i rpexpcld ltsubrpd eflegeo wph c1 c1 cB c2 cexp co cmin co cmin co
      cB c2 cexp co c1 cdiv wph c1 cB c2 cexp co wph 1cnd wph cB c2 cexp co
      wph cB c2 rmrtlog.b c2 cz wcel wph 2z a1i rpexpcld rpcnd nncand oveq2d
      breqtrd wph c1 cB c2 cexp co cmin co ce cfv c1 cB c2 cexp co cdiv co wph
      c1 cB c2 cexp co cmin co wph c1 cB c2 cexp co wph 1red wph cB c2 cexp co
      wph cB c2 rmrtlog.b c2 cz wcel wph 2z a1i rpexpcld rpred resubcld
      rpefcld wph c1 cB c2 cexp co c1 crp wcel wph 1rp a1i wph cB c2 rmrtlog.b
      c2 cz wcel wph 2z a1i rpexpcld rpdivcld logled mpbid wph c1 cB c2 cexp
      co cmin co wph c1 cB c2 cexp co wph 1red wph cB c2 cexp co wph cB c2
      rmrtlog.b c2 cz wcel wph 2z a1i rpexpcld rpred resubcld relogefd wph cB
      rmrtlog.b rmrtlogsq 3brtr3d letrd wph cC c1 cB cdiv co clog cfv c2 wph
      cC rmrtlog.c rpred wph c1 cB cdiv co wph c1 cB c1 crp wcel wph 1rp a1i
      rmrtlog.b rpdivcld relogcld c2 crp wcel wph 2rp a1i ledivmuld mpbird $.
$}

$}

${
  rmrtloss.1 $e |- ( ph -> R e. RR ) $.
  rmrtloss.2 $e |- ( ph -> 0 < R ) $.
  rmrtloss.3 $e |- ( ph -> R < 1 ) $.
  rmrtloss.a $e |- ( ph -> A e. RR+ ) $.
  rmrtloss.g $e |- ( ph -> A <_ ( ( 1 - R ) / ( 1 + R ) ) ) $.
  $( Uniform squared deficit on a fixed layer. $)
  rmrtgaplb $p |- ( ph -> ( A ^ 2 ) <_ ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 +
    R ) ) ^ 2 ) ) ) $=
    wph cA c2 cexp co c1 cR cmin co c1 cR caddc co cdiv co c2 cexp co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co c2 cexp co cmin co cle wph cA
      c1 cR cmin co c1 cR caddc co cdiv co cle wbr cA c2 cexp co c1 cR cmin co
      c1 cR caddc co cdiv co c2 cexp co cle wbr rmrtloss.g wph cA c1 cR cmin
      co c1 cR caddc co cdiv co wph cA rmrtloss.a rpred wph c1 cR cmin co c1
      cR caddc co cdiv co wph cR rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrttau
      rpred wph cA rmrtloss.a rpge0d wph c1 cR cmin co c1 cR caddc co cdiv co
      wph cR rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrttau rpge0d le2sqd mpbid wph
      cR rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrtgap breqtrrd $.
  $( Uniform lower bound on the logarithm of the reciprocal factor. $)
  rmrtloss $p |- ( ph -> ( ( A ^ 2 ) / 2 ) <_ ( log ` ( 1 / ( ( 2 x. ( sqrt `
    R ) ) / ( 1 + R ) ) ) ) ) $=
    wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cA c2 cexp co wph cR
      rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrtrp wph cA c2 rmrtloss.a c2 cz wcel
      wph 2z a1i rpexpcld wph cA cR rmrtloss.1 rmrtloss.2 rmrtloss.3
      rmrtloss.a rmrtloss.g rmrtgaplb rmrtloghalf $.
  $( The logarithmic cost of each failed scan is bounded away from zero. $)
  rmrtlossneg $p |- ( ph -> ( ( A ^ 2 ) / 2 ) <_ -u ( log ` ( ( 2 x. ( sqrt `
    R ) ) / ( 1 + R ) ) ) ) $=
    wph cA c2 cexp co c2 cdiv co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cdiv co clog cfv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      clog cfv cneg cle wph cA cR rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrtloss.a
      rmrtloss.g rmrtloss wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      wph cR rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrtrp rmrtlogrec breqtrd $.
${
  rmrtdecr.x $e |- ( ph -> X e. RR+ ) $.
  rmrtdecr.y $e |- ( ph -> Y = ( X x. ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) )
    ) $.
  $( One failed scan spends at least the stated logarithmic cost. $)
  rmrtdecr $p |- ( ph -> ( ( A ^ 2 ) / 2 ) <_ ( ( log ` X ) - ( log ` Y ) ) )
    $=
    wph cA c2 cexp co c2 cdiv co cc0 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co clog cfv cmin co cX clog cfv cY clog cfv cmin co cle wph cA c2
      cexp co c2 cdiv co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co clog
      cfv cneg cc0 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co clog cfv
      cmin co cle wph cA cR rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrtloss.a
      rmrtloss.g rmrtlossneg c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      clog cfv cneg cc0 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co clog
      cfv cmin co wceq wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co clog
      cfv df-neg a1i breqtrd wph cX clog cfv cY clog cfv cmin co cX clog cfv
      cc0 caddc co cX clog cfv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      clog cfv caddc co cmin co cc0 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co clog cfv cmin co wph cX clog cfv cX clog cfv cc0 caddc co cY
      clog cfv cX clog cfv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co clog
      cfv caddc co cmin wph cX clog cfv cc0 caddc co cX clog cfv wph cX clog
      cfv wph cX clog cfv wph cX rmrtdecr.x relogcld recnd addridd eqcomd wph
      cY clog cfv cX c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cmul co
      clog cfv cX clog cfv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co clog
      cfv caddc co wph cY cX c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cmul co clog rmrtdecr.y fveq2d wph cX c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co rmrtdecr.x wph cR rmrtloss.1 rmrtloss.2 rmrtloss.3
      rmrtrp relogmuld eqtrd oveq12d wph cX clog cfv cc0 c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co clog cfv wph cX clog cfv wph cX rmrtdecr.x
      relogcld recnd wph 0cnd wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co clog cfv wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmrtloss.1 rmrtloss.2 rmrtloss.3 rmrtrp relogcld recnd pnpcand eqtrd
      breqtrrd $.
$}

$}

${
  rmrtstep.c $e |- ( ph -> C e. RR+ ) $.
  rmrtstep.n $e |- ( ph -> N e. NN0 ) $.
  rmrtstep.x $e |- ( ph -> X e. RR ) $.
  rmrtstep.y $e |- ( ph -> Y e. RR ) $.
  rmrtstep.z $e |- ( ph -> Z e. RR ) $.
  rmrtstep.i $e |- ( ph -> ( X + ( N x. C ) ) <_ Z ) $.
  rmrtstep.s $e |- ( ph -> C <_ ( X - Y ) ) $.
  $( A decrease of at least the fixed cost preserves the cumulative budget. $)
  rmrtstep $p |- ( ph -> ( Y + ( ( N + 1 ) x. C ) ) <_ Z ) $=
    wph cY cN c1 caddc co cC cmul co caddc co cY cC caddc co cN cC cmul co
      caddc co cZ cle wph cY cN c1 caddc co cC cmul co caddc co cY cN cC cmul
      co cC caddc co caddc co cY cN cC cmul co caddc co cC caddc co cY cC
      caddc co cN cC cmul co caddc co wph cN c1 caddc co cC cmul co cN cC cmul
      co cC caddc co cY caddc wph cN cC wph cN rmrtstep.n nn0cnd wph cC
      rmrtstep.c rpcnd adddirp1d oveq2d wph cY cN cC cmul co cC wph cY
      rmrtstep.y recnd wph cN cC cmul co wph cN cC wph cN rmrtstep.n nn0red
      wph cC rmrtstep.c rpred remulcld recnd wph cC rmrtstep.c rpcnd addassd
      wph cY cN cC cmul co cC wph cY rmrtstep.y recnd wph cN cC cmul co wph cN
      cC wph cN rmrtstep.n nn0red wph cC rmrtstep.c rpred remulcld recnd wph
      cC rmrtstep.c rpcnd add32d 3eqtr2d wph cY cC caddc co cN cC cmul co
      caddc co cX cN cC cmul co caddc co cZ wph cY cC caddc co cN cC cmul co
      wph cY cC rmrtstep.y wph cC rmrtstep.c rpred readdcld wph cN cC wph cN
      rmrtstep.n nn0red wph cC rmrtstep.c rpred remulcld readdcld wph cX cN cC
      cmul co rmrtstep.x wph cN cC wph cN rmrtstep.n nn0red wph cC rmrtstep.c
      rpred remulcld readdcld rmrtstep.z wph cY cC caddc co cX cN cC cmul co
      wph cY cC rmrtstep.y wph cC rmrtstep.c rpred readdcld rmrtstep.x wph cN
      cC wph cN rmrtstep.n nn0red wph cC rmrtstep.c rpred remulcld wph cY cC
      caddc co cX cle wbr cC cX cY cmin co cle wbr rmrtstep.s wph cY cC cX
      rmrtstep.y wph cC rmrtstep.c rpred rmrtstep.x leaddsub2d mpbird leadd1dd
      rmrtstep.i letrd eqbrtrd $.
$}

${
  rmrtceil.c $e |- ( ph -> C e. RR+ ) $.
  rmrtceil.n $e |- ( ph -> N e. NN0 ) $.
  rmrtceil.x $e |- ( ph -> X e. RR ) $.
  rmrtceil.y $e |- ( ph -> Y e. RR ) $.
  rmrtceil.z $e |- ( ph -> Z e. RR ) $.
  rmrtceil.l $e |- ( ph -> Y <_ X ) $.
  rmrtceil.i $e |- ( ph -> ( X + ( N x. C ) ) <_ Z ) $.
  $( A lower bound on the remaining value bounds the number of steps. $)
  rmrtceil $p |- ( ph -> N <_ ( ( Z - Y ) / C ) ) $=
    wph cN cC cmul co cZ cY cmin co cle wbr cN cZ cY cmin co cC cdiv co cle
      wbr wph cY cN cC cmul co caddc co cZ cle wbr cN cC cmul co cZ cY cmin co
      cle wbr wph cY cN cC cmul co caddc co cX cN cC cmul co caddc co cZ wph
      cY cN cC cmul co rmrtceil.y wph cN cC wph cN rmrtceil.n nn0red wph cC
      rmrtceil.c rpred remulcld readdcld wph cX cN cC cmul co rmrtceil.x wph
      cN cC wph cN rmrtceil.n nn0red wph cC rmrtceil.c rpred remulcld readdcld
      rmrtceil.z wph cY cX cN cC cmul co rmrtceil.y rmrtceil.x wph cN cC wph
      cN rmrtceil.n nn0red wph cC rmrtceil.c rpred remulcld rmrtceil.l
      leadd1dd rmrtceil.i letrd wph cY cN cC cmul co cZ rmrtceil.y wph cN cC
      wph cN rmrtceil.n nn0red wph cC rmrtceil.c rpred remulcld rmrtceil.z
      leaddsub2d mpbid wph cN cZ cY cmin co cC wph cN rmrtceil.n nn0red wph cZ
      cY rmrtceil.z rmrtceil.y resubcld rmrtceil.c lemuldivd mpbid $.
$}

${
  $d m C $.
  $d m D $.
  $d m F $.
  $d m ph $.
  $d n C $.
  $d n D $.
  $d n F $.
  $d n ph $.
  $d m n $.
  rmrtiter.f $e |- ( ph -> F : NN0 --> RR+ ) $.
  rmrtiter.c $e |- ( ph -> C e. RR+ ) $.
  rmrtiter.d $e |- ( ph -> D e. RR+ ) $.
  rmrtiter.l $e |- ( ( ph /\ n e. NN0 ) -> D <_ ( F ` n ) ) $.
  rmrtiter.g $e |- ( ( ( ph /\ n e. NN0 ) /\ n <_ ( ( ( log ` ( F ` 0 ) ) - (
    log ` D ) ) / C ) ) -> C <_ ( ( log ` ( F ` n ) ) - ( log ` ( F ` ( n + 1
    ) ) ) ) ) $.
  $( The logarithmic budget starts with equality at zero. $)
  rmrtinit $p |- ( ph -> ( ( log ` ( F ` 0 ) ) + ( 0 x. C ) ) <_ ( log ` ( F `
    0 ) ) ) $=
    wph cc0 cF cfv clog cfv cc0 cC cmul co caddc co cc0 cF cfv clog cfv cc0 cF
      cfv clog cfv cle wph cc0 cF cfv clog cfv cc0 cC cmul co caddc co cc0 cF
      cfv clog cfv cc0 caddc co cc0 cF cfv clog cfv wph cc0 cC cmul co cc0 cc0
      cF cfv clog cfv caddc wph cC wph cC rmrtiter.c rpcnd mul02d oveq2d wph
      cc0 cF cfv clog cfv wph cc0 cF cfv clog cfv wph cc0 cF cfv wph cn0 crp
      cc0 cF rmrtiter.f cc0 cn0 wcel wph 0nn0 a1i ffvelcdmd relogcld recnd
      addridd eqtrd wph cc0 cF cfv clog cfv wph cc0 cF cfv wph cn0 crp cc0 cF
      rmrtiter.f cc0 cn0 wcel wph 0nn0 a1i ffvelcdmd relogcld leidd eqbrtrd $.
  $( The induction hypothesis places the current index within the budget. $)
  rmrtiterlim $p |- ( ( ( ph /\ n e. NN0 ) /\ ( ( log ` ( F ` n ) ) + ( n x. C
    ) ) <_ ( log ` ( F ` 0 ) ) ) -> n <_ ( ( ( log ` ( F ` 0 ) ) - ( log ` D )
    ) / C ) ) $=
    wph vn cv cn0 wcel wa vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0
      cF cfv clog cfv cle wbr wa cC vn cv vn cv cF cfv clog cfv cD clog cfv
      cc0 cF cfv clog cfv wph vn cv cn0 wcel wa cC crp wcel vn cv cF cfv clog
      cfv vn cv cC cmul co caddc co cc0 cF cfv clog cfv cle wbr wph cC crp
      wcel vn cv cn0 wcel rmrtiter.c adantr adantr wph vn cv cn0 wcel wa vn cv
      cn0 wcel vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog
      cfv cle wbr wph vn cv cn0 wcel simpr adantr wph vn cv cn0 wcel wa vn cv
      cF cfv clog cfv cr wcel vn cv cF cfv clog cfv vn cv cC cmul co caddc co
      cc0 cF cfv clog cfv cle wbr wph vn cv cn0 wcel wa vn cv cF cfv wph cn0
      crp vn cv cF rmrtiter.f ffvelcdmda relogcld adantr wph vn cv cn0 wcel wa
      cD clog cfv cr wcel vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0
      cF cfv clog cfv cle wbr wph vn cv cn0 wcel wa cD wph cD crp wcel vn cv
      cn0 wcel rmrtiter.d adantr relogcld adantr wph vn cv cn0 wcel wa cc0 cF
      cfv clog cfv cr wcel vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0
      cF cfv clog cfv cle wbr wph cc0 cF cfv clog cfv cr wcel vn cv cn0 wcel
      wph cc0 cF cfv wph cn0 crp cc0 cF rmrtiter.f cc0 cn0 wcel wph 0nn0 a1i
      ffvelcdmd relogcld adantr adantr wph vn cv cn0 wcel wa cD clog cfv vn cv
      cF cfv clog cfv cle wbr vn cv cF cfv clog cfv vn cv cC cmul co caddc co
      cc0 cF cfv clog cfv cle wbr wph vn cv cn0 wcel wa cD vn cv cF cfv cle
      wbr cD clog cfv vn cv cF cfv clog cfv cle wbr rmrtiter.l wph vn cv cn0
      wcel wa cD vn cv cF cfv wph cD crp wcel vn cv cn0 wcel rmrtiter.d adantr
      wph cn0 crp vn cv cF rmrtiter.f ffvelcdmda logled mpbid adantr wph vn cv
      cn0 wcel wa vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv
      clog cfv cle wbr simpr rmrtceil $.
  $( Cost of the next failure within the budget. $)
  rmrtiterstep $p |- ( ( ( ph /\ n e. NN0 ) /\ ( ( log ` ( F ` n ) ) + ( n x.
    C ) ) <_ ( log ` ( F ` 0 ) ) ) -> ( ( log ` ( F ` ( n + 1 ) ) ) + ( ( n +
    1 ) x. C ) ) <_ ( log ` ( F ` 0 ) ) ) $=
    wph vn cv cn0 wcel wa vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0
      cF cfv clog cfv cle wbr wa cC vn cv vn cv cF cfv clog cfv vn cv c1 caddc
      co cF cfv clog cfv cc0 cF cfv clog cfv wph vn cv cn0 wcel wa cC crp wcel
      vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog cfv cle
      wbr wph cC crp wcel vn cv cn0 wcel rmrtiter.c adantr adantr wph vn cv
      cn0 wcel wa vn cv cn0 wcel vn cv cF cfv clog cfv vn cv cC cmul co caddc
      co cc0 cF cfv clog cfv cle wbr wph vn cv cn0 wcel simpr adantr wph vn cv
      cn0 wcel wa vn cv cF cfv clog cfv cr wcel vn cv cF cfv clog cfv vn cv cC
      cmul co caddc co cc0 cF cfv clog cfv cle wbr wph vn cv cn0 wcel wa vn cv
      cF cfv wph cn0 crp vn cv cF rmrtiter.f ffvelcdmda relogcld adantr wph vn
      cv cn0 wcel wa vn cv c1 caddc co cF cfv clog cfv cr wcel vn cv cF cfv
      clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog cfv cle wbr wph vn cv
      cn0 wcel wa vn cv c1 caddc co cF cfv wph vn cv cn0 wcel wa cn0 crp vn cv
      c1 caddc co cF wph cn0 crp cF wf vn cv cn0 wcel rmrtiter.f adantr wph vn
      cv cn0 wcel wa vn cv c1 wph vn cv cn0 wcel simpr c1 cn0 wcel wph vn cv
      cn0 wcel wa 1nn0 a1i nn0addcld ffvelcdmd relogcld adantr wph vn cv cn0
      wcel wa cc0 cF cfv clog cfv cr wcel vn cv cF cfv clog cfv vn cv cC cmul
      co caddc co cc0 cF cfv clog cfv cle wbr wph cc0 cF cfv clog cfv cr wcel
      vn cv cn0 wcel wph cc0 cF cfv wph cn0 crp cc0 cF rmrtiter.f cc0 cn0 wcel
      wph 0nn0 a1i ffvelcdmd relogcld adantr adantr wph vn cv cn0 wcel wa vn
      cv cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog cfv cle wbr
      simpr wph vn cv cn0 wcel wa vn cv cF cfv clog cfv vn cv cC cmul co caddc
      co cc0 cF cfv clog cfv cle wbr wa wph vn cv cn0 wcel wa vn cv cc0 cF cfv
      clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vn cv cF cfv clog cfv
      vn cv c1 caddc co cF cfv clog cfv cmin co cle wbr wph vn cv cn0 wcel wa
      vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog cfv cle
      wbr simpl wph cC cD vn cF rmrtiter.f rmrtiter.c rmrtiter.d rmrtiter.l
      rmrtiter.g rmrtiterlim rmrtiter.g syl2anc rmrtstep $.
  $( Induction on failed steps gives a cumulative logarithmic bound. $)
  rmrtiter $p |- ( ( ph /\ n e. NN0 ) -> ( ( log ` ( F ` n ) ) + ( n x. C ) )
    <_ ( log ` ( F ` 0 ) ) ) $=
    wph vm cv cF cfv clog cfv vm cv cC cmul co caddc co cc0 cF cfv clog cfv
      cle wbr cc0 cF cfv clog cfv cc0 cC cmul co caddc co cc0 cF cfv clog cfv
      cle wbr vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog
      cfv cle wbr vn cv c1 caddc co cF cfv clog cfv vn cv c1 caddc co cC cmul
      co caddc co cc0 cF cfv clog cfv cle wbr vn cv cF cfv clog cfv vn cv cC
      cmul co caddc co cc0 cF cfv clog cfv cle wbr vm vn vn cv vm cv cc0 wceq
      vm cv cF cfv clog cfv vm cv cC cmul co caddc co cc0 cF cfv clog cfv cc0
      cC cmul co caddc co cc0 cF cfv clog cfv cle vm cv cc0 wceq vm cv cF cfv
      clog cfv cc0 cF cfv clog cfv vm cv cC cmul co cc0 cC cmul co caddc vm cv
      cc0 wceq vm cv cF cfv cc0 cF cfv clog vm cv cc0 cF fveq2 fveq2d vm cv
      cc0 cC cmul oveq1 oveq12d breq1d vm cv vn cv wceq vm cv cF cfv clog cfv
      vm cv cC cmul co caddc co vn cv cF cfv clog cfv vn cv cC cmul co caddc
      co cc0 cF cfv clog cfv cle vm cv vn cv wceq vm cv cF cfv clog cfv vn cv
      cF cfv clog cfv vm cv cC cmul co vn cv cC cmul co caddc vm cv vn cv wceq
      vm cv cF cfv vn cv cF cfv clog vm cv vn cv cF fveq2 fveq2d vm cv vn cv
      cC cmul oveq1 oveq12d breq1d vm cv vn cv c1 caddc co wceq vm cv cF cfv
      clog cfv vm cv cC cmul co caddc co vn cv c1 caddc co cF cfv clog cfv vn
      cv c1 caddc co cC cmul co caddc co cc0 cF cfv clog cfv cle vm cv vn cv
      c1 caddc co wceq vm cv cF cfv clog cfv vn cv c1 caddc co cF cfv clog cfv
      vm cv cC cmul co vn cv c1 caddc co cC cmul co caddc vm cv vn cv c1 caddc
      co wceq vm cv cF cfv vn cv c1 caddc co cF cfv clog vm cv vn cv c1 caddc
      co cF fveq2 fveq2d vm cv vn cv c1 caddc co cC cmul oveq1 oveq12d breq1d
      vm cv vn cv wceq vm cv cF cfv clog cfv vm cv cC cmul co caddc co vn cv
      cF cfv clog cfv vn cv cC cmul co caddc co cc0 cF cfv clog cfv cle vm cv
      vn cv wceq vm cv cF cfv clog cfv vn cv cF cfv clog cfv vm cv cC cmul co
      vn cv cC cmul co caddc vm cv vn cv wceq vm cv cF cfv vn cv cF cfv clog
      vm cv vn cv cF fveq2 fveq2d vm cv vn cv cC cmul oveq1 oveq12d breq1d wph
      cC cD vn cF rmrtiter.f rmrtiter.c rmrtiter.d rmrtiter.l rmrtiter.g
      rmrtinit wph cC cD vn cF rmrtiter.f rmrtiter.c rmrtiter.d rmrtiter.l
      rmrtiter.g rmrtiterstep nn0indd $.
  $( If every affordable index fails, every natural number is affordable. $)
  rmrtiterall $p |- ( ( ph /\ n e. NN0 ) -> n <_ ( ( ( log ` ( F ` 0 ) ) - (
    log ` D ) ) / C ) ) $=
    wph vn cv cn0 wcel wa vn cv cF cfv clog cfv vn cv cC cmul co caddc co cc0
      cF cfv clog cfv cle wbr vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC
      cdiv co cle wbr wph cC cD vn cF rmrtiter.f rmrtiter.c rmrtiter.d
      rmrtiter.l rmrtiter.g rmrtiter wph cC cD vn cF rmrtiter.f rmrtiter.c
      rmrtiter.d rmrtiter.l rmrtiter.g rmrtiterlim mpdan $.
  $( The Archimedean property excludes failure at all affordable indices. $)
  rmrtabs $p |- -. ph $=
    wph cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co vn cv clt wbr vn cn
      wrex wph cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co vn wph cc0
      cF cfv clog cfv cD clog cfv cmin co cC wph cc0 cF cfv clog cfv cD clog
      cfv wph cc0 cF cfv wph cn0 crp cc0 cF rmrtiter.f cc0 cn0 wcel wph 0nn0
      a1i ffvelcdmd relogcld wph cD rmrtiter.d relogcld resubcld wph cC
      rmrtiter.c rpred wph cC rmrtiter.c rpne0d redivcld archd wph cc0 cF cfv
      clog cfv cD clog cfv cmin co cC cdiv co vn cv clt wbr vn cn wph vn cv cn
      wcel wa vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr
      cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co vn cv clt wbr wn vn
      cv cn wcel wph vn cv cn0 wcel vn cv cc0 cF cfv clog cfv cD clog cfv cmin
      co cC cdiv co cle wbr vn cv nnnn0 wph cC cD vn cF rmrtiter.f rmrtiter.c
      rmrtiter.d rmrtiter.l rmrtiter.g rmrtiterall sylan2 wph vn cv cn wcel wa
      vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co wph vn cv cn
      wcel wa vn cv wph vn cv cn wcel simpr nnred wph cc0 cF cfv clog cfv cD
      clog cfv cmin co cC cdiv co cr wcel vn cv cn wcel wph cc0 cF cfv clog
      cfv cD clog cfv cmin co cC wph cc0 cF cfv clog cfv cD clog cfv wph cc0
      cF cfv wph cn0 crp cc0 cF rmrtiter.f cc0 cn0 wcel wph 0nn0 a1i ffvelcdmd
      relogcld wph cD rmrtiter.d relogcld resubcld wph cC rmrtiter.c rpred wph
      cC rmrtiter.c rpne0d redivcld adantr lenltd mpbid nrexdv pm2.65i $.
$}

${
  $d n C $.
  $d n D $.
  $d n F $.
  $d n ph $.
  $d k C $.
  $d k D $.
  $d k F $.
  $d k ph $.
  $d n k $.
  rmrtbudget.f $e |- ( ph -> F : NN0 --> RR+ ) $.
  rmrtbudget.c $e |- ( ph -> C e. RR+ ) $.
  rmrtbudget.d $e |- ( ph -> D e. RR+ ) $.
  rmrtbudget.l $e |- ( ( ph /\ k e. NN0 ) -> D <_ ( F ` k ) ) $.
  $( For a positive sequence bounded below, some index within the logarithmic
    budget must spend less than the fixed cost. $)
  rmrtbudget $p |- ( ph -> E. k e. NN0 ( k <_ ( ( ( log ` ( F ` 0 ) ) - ( log
    ` D ) ) / C ) /\ -. C <_ ( ( log ` ( F ` k ) ) - ( log ` ( F ` ( k + 1 ) )
    ) ) ) ) $=
    wph vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk
      cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn
      wa vk cn0 wrex wph vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv
      co cle wbr cC vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv
      cmin co cle wbr wn wa vk cn0 wrex wn wph vk cv cc0 cF cfv clog cfv cD
      clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog cfv vk cv c1
      caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex wn wa cC cD
      vn cF wph cn0 crp cF wf vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC
      cdiv co cle wbr cC vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog
      cfv cmin co cle wbr wn wa vk cn0 wrex wn rmrtbudget.f adantr wph cC crp
      wcel vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC
      vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr
      wn wa vk cn0 wrex wn rmrtbudget.c adantr wph cD crp wcel vk cv cc0 cF
      cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog
      cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex
      wn rmrtbudget.d adantr wph vn cv cn0 wcel cD vn cv cF cfv cle wbr vk cv
      cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv cF
      cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vk
      cn0 wrex wn wph vn cv cn0 wcel wa cD vk cv cF cfv cle wbr cD vn cv cF
      cfv cle wbr vk cn0 vn cv vk cv vn cv wceq vk cv cF cfv vn cv cF cfv cD
      cle vk cv vn cv cF fveq2 breq2d wph cD vk cv cF cfv cle wbr vk cn0 wral
      vn cv cn0 wcel wph cD vk cv cF cfv cle wbr vk cn0 rmrtbudget.l ralrimiva
      adantr wph vn cv cn0 wcel simpr rspcdva adantlr wph vk cv cc0 cF cfv
      clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog cfv
      vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex wn
      wa vn cv cn0 wcel wa vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC
      cdiv co cle wbr wa cC vn cv cF cfv clog cfv vn cv c1 caddc co cF cfv
      clog cfv cmin co cle wbr wph vk cv cc0 cF cfv clog cfv cD clog cfv cmin
      co cC cdiv co cle wbr cC vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv
      clog cfv cmin co cle wbr wn wa vk cn0 wrex wn wa vn cv cn0 wcel wa vn cv
      cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr wa cC vn cv
      cF cfv clog cfv vn cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn vk
      cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv
      cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa
      vk cn0 wrex wph vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co
      cle wbr cC vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin
      co cle wbr wn wa vk cn0 wrex wn vn cv cn0 wcel vn cv cc0 cF cfv clog cfv
      cD clog cfv cmin co cC cdiv co cle wbr simpllr wph vk cv cc0 cF cfv clog
      cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog cfv vk
      cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex wn wa
      vn cv cn0 wcel wa vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv
      co cle wbr wa cC vn cv cF cfv clog cfv vn cv c1 caddc co cF cfv clog cfv
      cmin co cle wbr wn wa vn cv cn0 wcel vn cv cc0 cF cfv clog cfv cD clog
      cfv cmin co cC cdiv co cle wbr cC vn cv cF cfv clog cfv vn cv c1 caddc
      co cF cfv clog cfv cmin co cle wbr wn wa vk cv cc0 cF cfv clog cfv cD
      clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog cfv vk cv c1
      caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex wph vk cv cc0
      cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv
      clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0
      wrex wn wa vn cv cn0 wcel vn cv cc0 cF cfv clog cfv cD clog cfv cmin co
      cC cdiv co cle wbr cC vn cv cF cfv clog cfv vn cv c1 caddc co cF cfv
      clog cfv cmin co cle wbr wn simpllr wph vk cv cc0 cF cfv clog cfv cD
      clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog cfv vk cv c1
      caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex wn wa vn cv
      cn0 wcel wa vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle
      wbr wa cC vn cv cF cfv clog cfv vn cv c1 caddc co cF cfv clog cfv cmin
      co cle wbr wn wa vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv
      co cle wbr cC vn cv cF cfv clog cfv vn cv c1 caddc co cF cfv clog cfv
      cmin co cle wbr wn wph vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC
      cdiv co cle wbr cC vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog
      cfv cmin co cle wbr wn wa vk cn0 wrex wn wa vn cv cn0 wcel wa vn cv cc0
      cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vn cv cF cfv
      clog cfv vn cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn simplr wph
      vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk
      cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn
      wa vk cn0 wrex wn wa vn cv cn0 wcel wa vn cv cc0 cF cfv clog cfv cD clog
      cfv cmin co cC cdiv co cle wbr wa cC vn cv cF cfv clog cfv vn cv c1
      caddc co cF cfv clog cfv cmin co cle wbr wn simpr jca vk cv cc0 cF cfv
      clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vk cv cF cfv clog cfv
      vk cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vn cv cc0 cF cfv
      clog cfv cD clog cfv cmin co cC cdiv co cle wbr cC vn cv cF cfv clog cfv
      vn cv c1 caddc co cF cfv clog cfv cmin co cle wbr wn wa vk vn cv cn0 vk
      cv vn cv wceq vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co
      cle wbr vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC cdiv co cle wbr
      cC vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co cle
      wbr wn cC vn cv cF cfv clog cfv vn cv c1 caddc co cF cfv clog cfv cmin
      co cle wbr wn vk cv vn cv cc0 cF cfv clog cfv cD clog cfv cmin co cC
      cdiv co cle breq1 vk cv vn cv wceq cC vk cv cF cfv clog cfv vk cv c1
      caddc co cF cfv clog cfv cmin co cle wbr cC vn cv cF cfv clog cfv vn cv
      c1 caddc co cF cfv clog cfv cmin co cle wbr vk cv vn cv wceq vk cv cF
      cfv clog cfv vk cv c1 caddc co cF cfv clog cfv cmin co vn cv cF cfv clog
      cfv vn cv c1 caddc co cF cfv clog cfv cmin co cC cle vk cv vn cv wceq vk
      cv cF cfv clog cfv vn cv cF cfv clog cfv vk cv c1 caddc co cF cfv clog
      cfv vn cv c1 caddc co cF cfv clog cfv cmin vk cv vn cv wceq vk cv cF cfv
      vn cv cF cfv clog vk cv vn cv wceq vk cv vn cv cF vk cv vn cv wceq id
      fveq2d fveq2d vk cv vn cv wceq vk cv c1 caddc co cF cfv vn cv c1 caddc
      co cF cfv clog vk cv vn cv wceq vk cv c1 caddc co vn cv c1 caddc co cF
      vk cv vn cv c1 caddc oveq1 fveq2d fveq2d oveq12d breq2d notbid anbi12d
      rspcev syl2anc mtand notnotrd rmrtabs imnani notnotrd $.
$}

${
  $d k A $.
  $d k D $.
  $d k F $.
  $d k ph $.
  rmrtstop.f $e |- ( ph -> F : NN0 --> RR+ ) $.
  rmrtstop.c $e |- ( ph -> A e. RR+ ) $.
  rmrtstop.d $e |- ( ph -> D e. RR+ ) $.
  rmrtstop.l $e |- ( ( ph /\ k e. NN0 ) -> D <_ ( F ` k ) ) $.
  rmrtstop.r $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> R e. RR ) $.
  rmrtstop.p $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> 0 < R ) $.
  rmrtstop.u $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> R < 1 ) $.
  rmrtstop.a $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> A <_ ( ( 1 - R ) / ( 1
    + R ) ) ) $.
  rmrtstop.s $e |- ( ( ( ph /\ k e. NN0 ) /\ -. ps ) -> ( F ` ( k + 1 ) ) = (
    ( F ` k ) x. ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) ) $.
  $( A scan succeeds within an explicit finite bound whenever every failed
    scan updates the positive inverse derivative by the stated factor, with
    uniform radial deficit and a positive lower bound on the derivative. $)
  rmrtstop $p |- ( ph -> E. k e. NN0 ( k <_ ( ( ( log ` ( F ` 0 ) ) - ( log `
    D ) ) / ( ( A ^ 2 ) / 2 ) ) /\ ps ) ) $=
    wph vk cv cc0 cF cfv clog cfv cD clog cfv cmin co cA c2 cexp co c2 cdiv co
      cdiv co cle wbr cA c2 cexp co c2 cdiv co vk cv cF cfv clog cfv vk cv c1
      caddc co cF cfv clog cfv cmin co cle wbr wn wa vk cn0 wrex vk cv cc0 cF
      cfv clog cfv cD clog cfv cmin co cA c2 cexp co c2 cdiv co cdiv co cle
      wbr wps wa vk cn0 wrex wph cA c2 cexp co c2 cdiv co cD vk cF rmrtstop.f
      wph cA rmrtstop.c rmrtcost rmrtstop.d rmrtstop.l rmrtbudget wph vk cv
      cc0 cF cfv clog cfv cD clog cfv cmin co cA c2 cexp co c2 cdiv co cdiv co
      cle wbr cA c2 cexp co c2 cdiv co vk cv cF cfv clog cfv vk cv c1 caddc co
      cF cfv clog cfv cmin co cle wbr wn wa vk cv cc0 cF cfv clog cfv cD clog
      cfv cmin co cA c2 cexp co c2 cdiv co cdiv co cle wbr wps wa vk cn0 wph
      vk cv cn0 wcel wa cA c2 cexp co c2 cdiv co vk cv cF cfv clog cfv vk cv
      c1 caddc co cF cfv clog cfv cmin co cle wbr wn wps vk cv cc0 cF cfv clog
      cfv cD clog cfv cmin co cA c2 cexp co c2 cdiv co cdiv co cle wbr wph vk
      cv cn0 wcel wa wps cA c2 cexp co c2 cdiv co vk cv cF cfv clog cfv vk cv
      c1 caddc co cF cfv clog cfv cmin co cle wbr wph vk cv cn0 wcel wa wps wn
      cA c2 cexp co c2 cdiv co vk cv cF cfv clog cfv vk cv c1 caddc co cF cfv
      clog cfv cmin co cle wbr wph vk cv cn0 wcel wa wps wn wa cA cR vk cv cF
      cfv vk cv c1 caddc co cF cfv rmrtstop.r rmrtstop.p rmrtstop.u wph vk cv
      cn0 wcel wa cA crp wcel wps wn wph cA crp wcel vk cv cn0 wcel rmrtstop.c
      adantr adantr rmrtstop.a wph vk cv cn0 wcel wa vk cv cF cfv crp wcel wps
      wn wph cn0 crp vk cv cF rmrtstop.f ffvelcdmda adantr rmrtstop.s rmrtdecr
      ex con1d anim2d reximdva mpd $.
$}
