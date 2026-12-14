${
  rmdiagtail.1 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagtail.2 $e |- ( ph -> |^| U = (/) ) $.
  rmdiagtail.3 $e |- ( ph -> N e. NN ) $.
  $( A free ultrafilter on the positive integers contains every terminal
    segment. $)
  rmdiagtail $p |- ( ph -> ( ZZ>= ` ( N + 1 ) ) e. U ) $=
    wph cn c1 cN cfz co cdif cN c1 caddc co cuz cfv cU wph cN cn0 wcel cn c1
      cN cfz co cdif cN c1 caddc co cuz cfv wceq wph cN rmdiagtail.3 nnnn0d cN
      nndiffz1 syl wph c1 cN cfz co cU wcel wn cn c1 cN cfz co cdif cU wcel
      wph c1 cN cfz co cU wcel cU cint c0 wne wph cU cint c0 wne wn cU cint c0
      wceq rmdiagtail.2 cU cint c0 wne wn cU cint c0 wceq wb wph cU cint c0
      nne a1i mpbird wph c1 cN cfz co cU wcel cU cint c0 wne wph c1 cN cfz co
      cU wcel wa cU cn cfil cfv wcel c1 cN cfz co cU wcel c1 cN cfz co cfn
      wcel cU cint c0 wne wph cU cn cfil cfv wcel c1 cN cfz co cU wcel wph cU
      cn cufil cfv wcel cU cn cfil cfv wcel rmdiagtail.1 cU cn ufilfil syl
      adantr wph c1 cN cfz co cU wcel simpr wph c1 cN cfz co cfn wcel c1 cN
      cfz co cU wcel wph c1 cN fzfid adantr c1 cN cfz co cU cn filfinnfr
      syl3anc ex mtod wph cU cn cufil cfv wcel c1 cN cfz co cn wss c1 cN cfz
      co cU wcel wn cn c1 cN cfz co cdif cU wcel wb rmdiagtail.1 wph c1 cn
      wcel c1 cN cfz co cn wss c1 cn wcel wph 1nn a1i c1 cN fzssnn syl c1 cN
      cfz co cU cn ufilb syl2anc mpbid eqeltrrd $.
$}

${
  rmdiagprefix.1 $e |- ( ph -> U e. ( Fil ` NN ) ) $.
  rmdiagprefix.2 $e |- ( ph -> H : NN --> U ) $.
  rmdiagprefix.3 $e |- ( ph -> N e. NN ) $.
  $( The intersection of a finite nonempty initial family of filter members
    still belongs to the filter. $)
  rmdiagprefix $p |- ( ph -> |^| ( H " ( 1 ... N ) ) e. U ) $=
    wph cH c1 cN cfz co cima cint cU cfi cfv cU wph cU cn cfil cfv wcel cH c1
      cN cfz co cima cU wss cH c1 cN cfz co cima c0 wne cH c1 cN cfz co cima
      cfn wcel w3a cH c1 cN cfz co cima cint cU cfi cfv wcel rmdiagprefix.1
      wph cH c1 cN cfz co cima cU wss cH c1 cN cfz co cima c0 wne cH c1 cN cfz
      co cima cfn wcel wph cH c1 cN cfz co cima cH crn cU cH c1 cN cfz co
      imassrn wph cn cU cH rmdiagprefix.2 frnd sstrid wph cH c1 cN cfz co cima
      c1 cH cfv wph cn c1 c1 cN cfz co cH wph cn cU cH rmdiagprefix.2 ffnd c1
      cn wcel wph 1nn a1i wph c1 c1 cuz cfv wcel cN c1 cuz cfv wcel c1 c1 cN
      cfz co wcel wph c1 cn c1 cuz cfv c1 cn wcel wph 1nn a1i nnuz eleqtrdi
      wph cN cn c1 cuz cfv rmdiagprefix.3 nnuz eleqtrdi c1 c1 cN eluzfz
      syl2anc fnfvimad ne0d wph cH wfun c1 cN cfz co cfn wcel cH c1 cN cfz co
      cima cfn wcel wph cn cU cH rmdiagprefix.2 ffund wph c1 cN fzfid cH c1 cN
      cfz co imafi syl2anc 3jca cH c1 cN cfz co cima cU cn cfil cfv elfir
      syl2anc wph cU cn cfil cfv wcel cU cfi cfv cU wceq rmdiagprefix.1 cU cn
      filfi syl eleqtrd $.
$}

${
  rmdiagchoices.1 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagchoices.2 $e |- ( ph -> |^| U = (/) ) $.
  rmdiagchoices.3 $e |- ( ph -> H : NN --> U ) $.
  rmdiagchoices.4 $e |- ( ph -> N e. NN ) $.
  rmdiagchoices.5 $e |- ( ph -> M e. NN ) $.
  $( At each stage one can choose an integer above the last one meeting all of
    the first prescribed sets. $)
  rmdiagchoices $p |- ( ph -> ( ( ZZ>= ` ( M + 1 ) ) i^i |^| ( H " ( 1 ... N )
    ) ) e. ( ~P NN \ { (/) } ) ) $=
    wph cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cn cpw c0 wph cM
      c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cn cU wph cU cn cfil
      cfv wcel cM c1 caddc co cuz cfv cU wcel cH c1 cN cfz co cima cint cU
      wcel cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cU wcel wph cU
      cn cufil cfv wcel cU cn cfil cfv wcel rmdiagchoices.1 cU cn ufilfil syl
      wph cU cM rmdiagchoices.1 rmdiagchoices.2 rmdiagchoices.5 rmdiagtail wph
      cU cH cN wph cU cn cufil cfv wcel cU cn cfil cfv wcel rmdiagchoices.1 cU
      cn ufilfil syl rmdiagchoices.3 rmdiagchoices.4 rmdiagprefix cM c1 caddc
      co cuz cfv cH c1 cN cfz co cima cint cU cn filin syl3anc wph cU cn cfil
      cfv wcel cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cU wcel cM
      c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cn wss wph cU cn cufil
      cfv wcel cU cn cfil cfv wcel rmdiagchoices.1 cU cn ufilfil syl wph cU cn
      cfil cfv wcel cM c1 caddc co cuz cfv cU wcel cH c1 cN cfz co cima cint
      cU wcel cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cU wcel wph
      cU cn cufil cfv wcel cU cn cfil cfv wcel rmdiagchoices.1 cU cn ufilfil
      syl wph cU cM rmdiagchoices.1 rmdiagchoices.2 rmdiagchoices.5 rmdiagtail
      wph cU cH cN wph cU cn cufil cfv wcel cU cn cfil cfv wcel
      rmdiagchoices.1 cU cn ufilfil syl rmdiagchoices.3 rmdiagchoices.4
      rmdiagprefix cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint cU cn
      filin syl3anc cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint cin cU cn
      filelss syl2anc elpwd wph cU cn cfil cfv wcel cM c1 caddc co cuz cfv cH
      c1 cN cfz co cima cint cin cU wcel cM c1 caddc co cuz cfv cH c1 cN cfz
      co cima cint cin c0 wne wph cU cn cufil cfv wcel cU cn cfil cfv wcel
      rmdiagchoices.1 cU cn ufilfil syl wph cU cn cfil cfv wcel cM c1 caddc co
      cuz cfv cU wcel cH c1 cN cfz co cima cint cU wcel cM c1 caddc co cuz cfv
      cH c1 cN cfz co cima cint cin cU wcel wph cU cn cufil cfv wcel cU cn
      cfil cfv wcel rmdiagchoices.1 cU cn ufilfil syl wph cU cM
      rmdiagchoices.1 rmdiagchoices.2 rmdiagchoices.5 rmdiagtail wph cU cH cN
      wph cU cn cufil cfv wcel cU cn cfil cfv wcel rmdiagchoices.1 cU cn
      ufilfil syl rmdiagchoices.3 rmdiagchoices.4 rmdiagprefix cM c1 caddc co
      cuz cfv cH c1 cN cfz co cima cint cU cn filin syl3anc cM c1 caddc co cuz
      cfv cH c1 cN cfz co cima cint cin cU cn fileln0 syl2anc eldifsnd $.
$}

${
  $d i j k n $.
  $d i H $.
  $d i U $.
  $d i ph $.
  $d j H $.
  $d j U $.
  $d j ph $.
  $d k H $.
  $d k U $.
  $d k ph $.
  $d n H $.
  $d n U $.
  $d n ph $.
  rmdiagdc.1 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagdc.2 $e |- ( ph -> |^| U = (/) ) $.
  rmdiagdc.3 $e |- ( ph -> H : NN --> U ) $.
  $( Dependent choice constructs a strictly progressive sequence meeting
    longer and longer prefixes. $)
  rmdiagdc $p |- ( ph -> E. k ( k : NN --> NN /\ ( k ` 1 ) = 1 /\ A. n e. NN (
    k ` ( n + 1 ) ) e. ( n ( i e. NN , j e. NN |-> ( ( ZZ>= ` ( j + 1 ) ) i^i
    |^| ( H " ( 1 ... i ) ) ) ) ( k ` n ) ) ) ) $=
    wph cn cvv wcel c1 cn wcel cn cn cxp cn cpw c0 csn cdif vi vj cn cn vj cv
      c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo wf cn cn vk cv
      wf c1 vk cv cfv c1 wceq vn cv c1 caddc co vk cv cfv vn cv vn cv vk cv
      cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint
      cin cmpo co wcel vn cn wral w3a vk wex cn cvv wcel wph nnex a1i c1 cn
      wcel wph 1nn a1i wph vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv
      cfz co cima cint cin cn cpw c0 csn cdif vi vj cn cn vj cv c1 caddc co
      cuz cfv cH c1 vi cv cfz co cima cint cin cmpo vi vj cn cn vj cv c1 caddc
      co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo vi vj cn cn vj cv c1
      caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo wceq wph vi vj cn
      cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo eqid
      a1i wph vi cv cn wcel vj cv cn wcel wa wa cU cH vj cv vi cv wph cU cn
      cufil cfv wcel vi cv cn wcel vj cv cn wcel wa rmdiagdc.1 adantr wph cU
      cint c0 wceq vi cv cn wcel vj cv cn wcel wa rmdiagdc.2 adantr wph cn cU
      cH wf vi cv cn wcel vj cv cn wcel wa rmdiagdc.3 adantr wph vi cv cn wcel
      vj cv cn wcel wa wa vi cv cn wcel vj cv cn wcel wph vi cv cn wcel vj cv
      cn wcel wa simpr simpld wph vi cv cn wcel vj cv cn wcel wa wa vi cv cn
      wcel vj cv cn wcel wph vi cv cn wcel vj cv cn wcel wa simpr simprd
      rmdiagchoices fmpod cn c1 vk vn vi vj cn cn vj cv c1 caddc co cuz cfv cH
      c1 vi cv cfz co cima cint cin cmpo c1 cvv cn 1z nnuz axdc4uz syl3anc $.
$}

${
  $d i j $.
  $d i H $.
  $d i N $.
  $d i M $.
  $d j H $.
  $d j N $.
  $d j M $.
  rmdiagstep.1 $e |- ( ph -> N e. NN ) $.
  rmdiagstep.2 $e |- ( ph -> M e. NN ) $.
  $( Evaluate the transition relation at a pair of positive integers. $)
  rmdiagstep $p |- ( ph -> ( N ( i e. NN , j e. NN |-> ( ( ZZ>= ` ( j + 1 ) )
    i^i |^| ( H " ( 1 ... i ) ) ) ) M ) = ( ( ZZ>= ` ( M + 1 ) ) i^i |^| ( H "
    ( 1 ... N ) ) ) ) $=
    wph cN cn wcel cM cn wcel cN cM vi vj cn cn vj cv c1 caddc co cuz cfv cH
      c1 vi cv cfz co cima cint cin cmpo co cM c1 caddc co cuz cfv cH c1 cN
      cfz co cima cint cin wceq rmdiagstep.1 rmdiagstep.2 vi vj cN cM cn cn vj
      cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cM c1 caddc co
      cuz cfv cH c1 cN cfz co cima cint cin vi vj cn cn vj cv c1 caddc co cuz
      cfv cH c1 vi cv cfz co cima cint cin cmpo vi cv cN wceq vj cv cM wceq wa
      vj cv c1 caddc co cuz cfv cM c1 caddc co cuz cfv cH c1 vi cv cfz co cima
      cint cH c1 cN cfz co cima cint vi cv cN wceq vj cv cM wceq wa vj cv c1
      caddc co cM c1 caddc co cuz vi cv cN wceq vj cv cM wceq wa vj cv cM c1
      caddc vi cv cN wceq vj cv cM wceq simpr oveq1d fveq2d vi cv cN wceq vj
      cv cM wceq wa cH c1 vi cv cfz co cima cH c1 cN cfz co cima vi cv cN wceq
      vj cv cM wceq wa c1 vi cv cfz co c1 cN cfz co cH vi cv cN wceq vj cv cM
      wceq wa vi cv cN c1 cfz vi cv cN wceq vj cv cM wceq simpl oveq2d imaeq2d
      inteqd ineq12d vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co
      cima cint cin cmpo eqid cM c1 caddc co cuz cfv cH c1 cN cfz co cima cint
      cM c1 caddc co cuz fvex inex1 ovmpoa syl2anc $.
$}

${
  $d i j n $.
  $d i H $.
  $d i K $.
  $d j H $.
  $d j K $.
  $d n H $.
  $d n K $.
  rmdiaginc.1 $e |- ( ph -> K : NN --> NN ) $.
  rmdiaginc.2 $e |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( n ( i e. NN , j
    e. NN |-> ( ( ZZ>= ` ( j + 1 ) ) i^i |^| ( H " ( 1 ... i ) ) ) ) ( K ` n )
    ) ) $.
  $( The first restriction on each chosen value forces strict increase. $)
  rmdiaginc $p |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( ZZ>= ` ( ( K ` n )
    + 1 ) ) ) $=
    wph vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1 caddc
      co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co wcel vn cn wral vn
      cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn cn wral
      rmdiaginc.2 wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv vn cv cK cfv
      vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin
      cmpo co wcel vn cn wral vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc
      co cuz cfv wcel vn cn wral wi rmdiaginc.1 cn cn cK wf vn cv c1 caddc co
      cK cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi
      cv cfz co cima cint cin cmpo co wcel vn cv c1 caddc co cK cfv vn cv cK
      cfv c1 caddc co cuz cfv wcel vn cn cn cn cK wf vn cv cn wcel wa vn cv c1
      caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv
      cH c1 vi cv cfz co cima cint cin cmpo co wcel vn cv c1 caddc co cK cfv
      vn cv cK cfv c1 caddc co cuz cfv wcel cn cn cK wf vn cv cn wcel wa vn cv
      c1 caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz
      cfv cH c1 vi cv cfz co cima cint cin cmpo co wcel wa vn cv cK cfv c1
      caddc co cuz cfv cH c1 vn cv cfz co cima cint vn cv c1 caddc co cK cfv
      cn cn cK wf vn cv cn wcel wa vn cv c1 caddc co cK cfv vn cv vn cv cK cfv
      vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin
      cmpo co wcel wa vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn
      vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co vn cv
      cK cfv c1 caddc co cuz cfv cH c1 vn cv cfz co cima cint cin cn cn cK wf
      vn cv cn wcel wa vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn
      vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co wcel
      simpr cn cn cK wf vn cv cn wcel wa vn cv vn cv cK cfv vi vj cn cn vj cv
      c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co vn cv cK
      cfv c1 caddc co cuz cfv cH c1 vn cv cfz co cima cint cin wceq vn cv c1
      caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv
      cH c1 vi cv cfz co cima cint cin cmpo co wcel cn cn cK wf vn cv cn wcel
      wa vi vj cH vn cv cK cfv vn cv cn cn cK wf vn cv cn wcel simpr cn cn cK
      wf vn cv cn wcel wa cn cn vn cv cK cn cn cK wf vn cv cn wcel simpl cn cn
      cK wf vn cv cn wcel simpr ffvelcdmd rmdiagstep adantr eleqtrd elin1d ex
      ralimdva syl mpd $.
$}

${
  $d i j n $.
  $d i H $.
  $d i K $.
  $d i N $.
  $d j H $.
  $d j K $.
  $d j N $.
  $d n H $.
  $d n K $.
  $d n N $.
  rmdiagelem.1 $e |- ( ph -> K : NN --> NN ) $.
  rmdiagelem.2 $e |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( n ( i e. NN , j
    e. NN |-> ( ( ZZ>= ` ( j + 1 ) ) i^i |^| ( H " ( 1 ... i ) ) ) ) ( K ` n )
    ) ) $.
  rmdiagelem.3 $e |- ( ph -> N e. NN ) $.
  $( The second restriction on a new value makes it a member of every set in
    the current prefix. $)
  rmdiagelem $p |- ( ph -> ( K ` ( N + 1 ) ) e. |^| ( H " ( 1 ... N ) ) ) $=
    wph cN cK cfv c1 caddc co cuz cfv cH c1 cN cfz co cima cint cN c1 caddc co
      cK cfv wph cN c1 caddc co cK cfv cN cN cK cfv vi vj cn cn vj cv c1 caddc
      co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co cN cK cfv c1 caddc
      co cuz cfv cH c1 cN cfz co cima cint cin wph vn cv c1 caddc co cK cfv vn
      cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co
      cima cint cin cmpo co wcel vn cn wral cN c1 caddc co cK cfv cN cN cK cfv
      vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin
      cmpo co wcel rmdiagelem.2 wph cN cn wcel vn cv c1 caddc co cK cfv vn cv
      vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co
      cima cint cin cmpo co wcel vn cn wral cN c1 caddc co cK cfv cN cN cK cfv
      vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin
      cmpo co wcel wi rmdiagelem.3 vn cv c1 caddc co cK cfv vn cv vn cv cK cfv
      vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin
      cmpo co wcel cN c1 caddc co cK cfv cN cN cK cfv vi vj cn cn vj cv c1
      caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co wcel vn cN cn
      vn cv cN wceq vn cv c1 caddc co cK cfv cN c1 caddc co cK cfv vn cv vn cv
      cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima
      cint cin cmpo co cN cN cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH
      c1 vi cv cfz co cima cint cin cmpo co vn cv cN wceq vn cv c1 caddc co cN
      c1 caddc co cK vn cv cN wceq vn cv cN c1 caddc vn cv cN wceq id oveq1d
      fveq2d vn cv cN wceq vn cv cN vn cv cK cfv cN cK cfv vi vj cn cn vj cv
      c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo vn cv cN wceq
      id vn cv cN wceq vn cv cN cK vn cv cN wceq id fveq2d oveq12d eleq12d
      rspcv syl mpd wph vi vj cH cN cK cfv cN rmdiagelem.3 wph cn cn cN cK
      rmdiagelem.1 rmdiagelem.3 ffvelcdmd rmdiagstep eleqtrd elin2d $.
$}

${
  $d i j n $.
  $d i H $.
  $d i K $.
  $d i T $.
  $d i M $.
  $d j H $.
  $d j K $.
  $d j T $.
  $d j M $.
  $d n H $.
  $d n K $.
  $d n T $.
  $d n M $.
  rmdiagthrough.1 $e |- ( ph -> H : NN --> U ) $.
  rmdiagthrough.2 $e |- ( ph -> K : NN --> NN ) $.
  rmdiagthrough.3 $e |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( n ( i e. NN
    , j e. NN |-> ( ( ZZ>= ` ( j + 1 ) ) i^i |^| ( H " ( 1 ... i ) ) ) ) ( K `
    n ) ) ) $.
  rmdiagthrough.4 $e |- ( ph -> T e. NN ) $.
  rmdiagthrough.5 $e |- ( ph -> M e. ( ZZ>= ` ( T + 1 ) ) ) $.
  $( From the next index onwards the sequence stays in each given set of the
    enumeration. $)
  rmdiagthrough $p |- ( ph -> ( K ` M ) e. ( H ` T ) ) $=
    wph cH c1 cM c1 cmin co cfz co cima cint cT cH cfv cM cK cfv wph cT cH cfv
      cH c1 cM c1 cmin co cfz co cima wcel cH c1 cM c1 cmin co cfz co cima
      cint cT cH cfv wss wph cn cT c1 cM c1 cmin co cfz co cH wph cn cU cH
      rmdiagthrough.1 ffnd rmdiagthrough.4 wph cT c1 cuz cfv wcel cM c1 cmin
      co cT cuz cfv wcel cT c1 cM c1 cmin co cfz co wcel wph cT cn c1 cuz cfv
      rmdiagthrough.4 nnuz eleqtrdi wph cT cz wcel cM cT c1 caddc co cuz cfv
      wcel cM c1 cmin co cT cuz cfv wcel wph cT rmdiagthrough.4 nnzd
      rmdiagthrough.5 cT cM eluzp1m1 syl2anc cT c1 cM c1 cmin co eluzfz
      syl2anc fnfvimad cT cH cfv cH c1 cM c1 cmin co cfz co cima intss1 syl
      wph cM c1 cmin co c1 caddc co cK cfv cM cK cfv cH c1 cM c1 cmin co cfz
      co cima cint wph cM c1 cmin co c1 caddc co cM cK wph cM c1 wph cM wph cT
      c1 caddc co cuz cfv cn cM wph cT c1 caddc co cn wcel cT c1 caddc co cuz
      cfv cn wss wph cT rmdiagthrough.4 peano2nnd cT c1 caddc co uznnssnn syl
      rmdiagthrough.5 sseldd nncnd wph 1cnd npcand fveq2d wph vi vj vn cH cK
      cM c1 cmin co rmdiagthrough.2 rmdiagthrough.3 wph cT cuz cfv cn cM c1
      cmin co wph cT cn wcel cT cuz cfv cn wss rmdiagthrough.4 cT uznnssnn syl
      wph cT cz wcel cM cT c1 caddc co cuz cfv wcel cM c1 cmin co cT cuz cfv
      wcel wph cT rmdiagthrough.4 nnzd rmdiagthrough.5 cT cM eluzp1m1 syl2anc
      sseldd rmdiagelem eqeltrrd sseldd $.
$}

${
  $d i j n t m $.
  $d i H $.
  $d i K $.
  $d i T $.
  $d i S $.
  $d j H $.
  $d j K $.
  $d j T $.
  $d j S $.
  $d n H $.
  $d n K $.
  $d n T $.
  $d n S $.
  $d t H $.
  $d t K $.
  $d t T $.
  $d t S $.
  $d m H $.
  $d m K $.
  $d m T $.
  $d m S $.
  $d m ph $.
  rmdiagevent.1 $e |- ( ph -> H : NN --> U ) $.
  rmdiagevent.2 $e |- ( ph -> K : NN --> NN ) $.
  rmdiagevent.3 $e |- ( ph -> A. n e. NN ( K ` ( n + 1 ) ) e. ( n ( i e. NN ,
    j e. NN |-> ( ( ZZ>= ` ( j + 1 ) ) i^i |^| ( H " ( 1 ... i ) ) ) ) ( K ` n
    ) ) ) $.
  rmdiagevent.4 $e |- ( ph -> T e. NN ) $.
  rmdiagevent.5 $e |- ( ph -> S = ( H ` T ) ) $.
  $( Every member of the enumerated family eventually contains the chosen
    sequence. $)
  rmdiagevent $p |- ( ph -> E. t e. NN A. m e. ( ZZ>= ` t ) ( K ` m ) e. S )
    $=
    wph vm cv cK cfv cS wcel vm vt cv cuz cfv wral vm cv cK cfv cS wcel vm cT
      c1 caddc co cuz cfv wral vt cT c1 caddc co cn vt cv cT c1 caddc co wceq
      vm cv cK cfv cS wcel vm vt cv cuz cfv cT c1 caddc co cuz cfv vt cv cT c1
      caddc co wceq vt cv cT c1 caddc co cuz vt cv cT c1 caddc co wceq id
      fveq2d raleqdv wph cT rmdiagevent.4 peano2nnd wph vm cv cK cfv cS wcel
      vm cT c1 caddc co cuz cfv wph vm cv cT c1 caddc co cuz cfv wcel wa vm cv
      cK cfv cT cH cfv cS wph vm cv cT c1 caddc co cuz cfv wcel wa cT cU vi vj
      vn cH cK vm cv wph cn cU cH wf vm cv cT c1 caddc co cuz cfv wcel
      rmdiagevent.1 adantr wph cn cn cK wf vm cv cT c1 caddc co cuz cfv wcel
      rmdiagevent.2 adantr wph vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi
      vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo
      co wcel vn cn wral vm cv cT c1 caddc co cuz cfv wcel rmdiagevent.3
      adantr wph cT cn wcel vm cv cT c1 caddc co cuz cfv wcel rmdiagevent.4
      adantr wph vm cv cT c1 caddc co cuz cfv wcel simpr rmdiagthrough wph cS
      cT cH cfv wceq vm cv cT c1 caddc co cuz cfv wcel rmdiagevent.5 adantr
      eleqtrrd ralrimiva rspcedvdw $.
$}

${
  $d i j n t m s a $.
  $d i H $.
  $d i K $.
  $d i E $.
  $d i U $.
  $d j H $.
  $d j K $.
  $d j E $.
  $d j U $.
  $d n H $.
  $d n K $.
  $d n E $.
  $d n U $.
  $d t H $.
  $d t K $.
  $d t E $.
  $d t U $.
  $d m H $.
  $d m K $.
  $d m E $.
  $d m U $.
  $d s H $.
  $d s K $.
  $d s E $.
  $d s U $.
  $d a H $.
  $d a K $.
  $d a E $.
  $d a U $.
  $d m ph $.
  $d s ph $.
  $d a ph $.
  rmdiagfollow.1 $e |- ( ph -> E C_ U ) $.
  rmdiagfollow.2 $e |- ( ph -> H : NN -onto-> ( E u. { NN } ) ) $.
  rmdiagfollow.3 $e |- ( ph -> ( K : NN --> NN /\ ( K ` 1 ) = 1 /\ A. n e. NN
    ( K ` ( n + 1 ) ) e. ( n ( i e. NN , j e. NN |-> ( ( ZZ>= ` ( j + 1 ) )
    i^i |^| ( H " ( 1 ... i ) ) ) ) ( K ` n ) ) ) ) $.
  rmdiagfollow.4 $e |- ( ph -> NN e. U ) $.
  $( Turn a dependent-choice sequence for a padded enumeration into a common
    eventual subsequence. $)
  rmdiagfollow $p |- ( ph -> ( K : NN --> NN /\ A. n e. NN ( K ` ( n + 1 ) )
    e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) /\ A. s e. E E. t e. NN A. m e. ( ZZ>= ` t
    ) ( K ` m ) e. s ) ) $=
    wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv
      wcel vn cn wral vm cv cK cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex
      vs cE wral wph cn cn cK wf c1 cK cfv c1 wceq vn cv c1 caddc co cK cfv vn
      cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co
      cima cint cin cmpo co wcel vn cn wral rmdiagfollow.3 simp1d wph vi vj vn
      cH cK wph cn cn cK wf c1 cK cfv c1 wceq vn cv c1 caddc co cK cfv vn cv
      vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co
      cima cint cin cmpo co wcel vn cn wral rmdiagfollow.3 simp1d wph cn cn cK
      wf c1 cK cfv c1 wceq vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi vj
      cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co
      wcel vn cn wral rmdiagfollow.3 simp3d rmdiaginc wph vm cv cK cfv vs cv
      wcel vm vt cv cuz cfv wral vt cn wrex vs cE wph vs cv cE wcel wa vs cv
      va cv cH cfv wceq vm cv cK cfv vs cv wcel vm vt cv cuz cfv wral vt cn
      wrex va cn wph vs cv cE wcel wa cn cE cn csn cun cH wfo vs cv cE cn csn
      cun wcel vs cv va cv cH cfv wceq va cn wrex wph cn cE cn csn cun cH wfo
      vs cv cE wcel rmdiagfollow.2 adantr wph vs cv cE wcel wa vs cv cE wcel
      vs cv cE cn csn cun wcel wph vs cv cE wcel simpr vs cv cE cn csn elun1
      syl va cn cE cn csn cun vs cv cH foelrn syl2anc wph vs cv cE wcel wa va
      cv cn wcel vs cv va cv cH cfv wceq wa wa vt vs cv va cv cU vi vj vm vn
      cH cK wph vs cv cE wcel wa cn cU cH wf va cv cn wcel vs cv va cv cH cfv
      wceq wa wph cn cU cH wf vs cv cE wcel wph cn cE cn csn cun cU cH wph cn
      cE cn csn cun cH wfo cn cE cn csn cun cH wf rmdiagfollow.2 cn cE cn csn
      cun cH fof syl wph cE cn csn cU rmdiagfollow.1 wph cn cU rmdiagfollow.4
      snssd unssd fssd adantr adantr wph vs cv cE wcel wa cn cn cK wf va cv cn
      wcel vs cv va cv cH cfv wceq wa wph cn cn cK wf vs cv cE wcel wph cn cn
      cK wf c1 cK cfv c1 wceq vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi
      vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo
      co wcel vn cn wral rmdiagfollow.3 simp1d adantr adantr wph vs cv cE wcel
      wa vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1
      caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co wcel vn cn
      wral va cv cn wcel vs cv va cv cH cfv wceq wa wph vn cv c1 caddc co cK
      cfv vn cv vn cv cK cfv vi vj cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv
      cfz co cima cint cin cmpo co wcel vn cn wral vs cv cE wcel wph cn cn cK
      wf c1 cK cfv c1 wceq vn cv c1 caddc co cK cfv vn cv vn cv cK cfv vi vj
      cn cn vj cv c1 caddc co cuz cfv cH c1 vi cv cfz co cima cint cin cmpo co
      wcel vn cn wral rmdiagfollow.3 simp3d adantr adantr wph vs cv cE wcel wa
      va cv cn wcel vs cv va cv cH cfv wceq wa wa va cv cn wcel vs cv va cv cH
      cfv wceq wph vs cv cE wcel wa va cv cn wcel vs cv va cv cH cfv wceq wa
      simpr simpld wph vs cv cE wcel wa va cv cn wcel vs cv va cv cH cfv wceq
      wa wa va cv cn wcel vs cv va cv cH cfv wceq wph vs cv cE wcel wa va cv
      cn wcel vs cv va cv cH cfv wceq wa simpr simprd rmdiagevent rexlimddv
      ralrimiva 3jca $.
$}

${
  $d i j n t m s k h $.
  $d i E $.
  $d i U $.
  $d j E $.
  $d j U $.
  $d n E $.
  $d n U $.
  $d t E $.
  $d t U $.
  $d m E $.
  $d m U $.
  $d s E $.
  $d s U $.
  $d k E $.
  $d k U $.
  $d h E $.
  $d h U $.
  $d i ph $.
  $d j ph $.
  $d n ph $.
  $d m ph $.
  $d s ph $.
  $d k ph $.
  $d h ph $.
  rmdiagpick.1 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagpick.2 $e |- ( ph -> |^| U = (/) ) $.
  rmdiagpick.3 $e |- ( ph -> E C_ U ) $.
  rmdiagpick.4 $e |- ( ph -> E ~<_ _om ) $.
  $( For every countable subfamily of a free ultrafilter on the positive
    integers there is a strictly increasing sequence eventually in each of its
    members. $)
  rmdiagpick $p |- ( ph -> E. k ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 )
    ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\ A. s e. E E. t e. NN A. m e. ( ZZ>= `
    t ) ( k ` m ) e. s ) ) $=
    wph cn cE cn csn cun vh cv wfo cn cn vk cv wf vn cv c1 caddc co vk cv cfv
      vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral vm cv vk cv cfv vs
      cv wcel vm vt cv cuz cfv wral vt cn wrex vs cE wral w3a vk wex vh wph cE
      cn csn cun com cdom wbr cE cn csn cun c0 wne cn cE cn csn cun vh cv wfo
      vh wex wph cE com cdom wbr cn csn com cdom wbr cE cn csn cun com cdom
      wbr rmdiagpick.4 wph cn cvv wcel cn csn com cdom wbr cn cvv wcel wph
      nnex a1i cn cvv snct syl cE cn csn unctb syl2anc wph cE cn csn cun cn
      wph cn cn csn wcel cn cE cn csn cun wcel cn cn csn wcel wph cn nnex snid
      a1i cn cn csn cE elun2 syl ne0d cE cn csn cun vh nnfoctb syl2anc wph cn
      cE cn csn cun vh cv wfo wa cn cn vk cv wf c1 vk cv cfv c1 wceq vn cv c1
      caddc co vk cv cfv vn cv vn cv vk cv cfv vi vj cn cn vj cv c1 caddc co
      cuz cfv vh cv c1 vi cv cfz co cima cint cin cmpo co wcel vn cn wral w3a
      vk wex cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz
      cfv wral vt cn wrex vs cE wral w3a vk wex wph cn cE cn csn cun vh cv wfo
      wa cU vi vj vk vn vh cv wph cU cn cufil cfv wcel cn cE cn csn cun vh cv
      wfo rmdiagpick.1 adantr wph cU cint c0 wceq cn cE cn csn cun vh cv wfo
      rmdiagpick.2 adantr wph cn cE cn csn cun vh cv wfo wa cn cE cn csn cun
      cU vh cv wph cn cE cn csn cun vh cv wfo wa cn cE cn csn cun vh cv wfo cn
      cE cn csn cun vh cv wf wph cn cE cn csn cun vh cv wfo simpr cn cE cn csn
      cun vh cv fof syl wph cn cE cn csn cun vh cv wfo wa cE cn csn cU wph cE
      cU wss cn cE cn csn cun vh cv wfo rmdiagpick.3 adantr wph cn cE cn csn
      cun vh cv wfo wa cn cU wph cn cU wcel cn cE cn csn cun vh cv wfo wph cU
      cn cfil cfv wcel cn cU wcel wph cU cn cufil cfv wcel cU cn cfil cfv wcel
      rmdiagpick.1 cU cn ufilfil syl cU cn filtop syl adantr snssd unssd fssd
      rmdiagdc wph cn cE cn csn cun vh cv wfo wa cn cn vk cv wf c1 vk cv cfv
      c1 wceq vn cv c1 caddc co vk cv cfv vn cv vn cv vk cv cfv vi vj cn cn vj
      cv c1 caddc co cuz cfv vh cv c1 vi cv cfz co cima cint cin cmpo co wcel
      vn cn wral w3a cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv
      cfv c1 caddc co cuz cfv wcel vn cn wral vm cv vk cv cfv vs cv wcel vm vt
      cv cuz cfv wral vt cn wrex vs cE wral w3a vk wph cn cE cn csn cun vh cv
      wfo wa cn cn vk cv wf c1 vk cv cfv c1 wceq vn cv c1 caddc co vk cv cfv
      vn cv vn cv vk cv cfv vi vj cn cn vj cv c1 caddc co cuz cfv vh cv c1 vi
      cv cfz co cima cint cin cmpo co wcel vn cn wral w3a cn cn vk cv wf vn cv
      c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs cE
      wral w3a wph cn cE cn csn cun vh cv wfo wa cn cn vk cv wf c1 vk cv cfv
      c1 wceq vn cv c1 caddc co vk cv cfv vn cv vn cv vk cv cfv vi vj cn cn vj
      cv c1 caddc co cuz cfv vh cv c1 vi cv cfz co cima cint cin cmpo co wcel
      vn cn wral w3a wa vt cU vi vj vm vn cE vh cv vk cv vs wph cn cE cn csn
      cun vh cv wfo wa cE cU wss cn cn vk cv wf c1 vk cv cfv c1 wceq vn cv c1
      caddc co vk cv cfv vn cv vn cv vk cv cfv vi vj cn cn vj cv c1 caddc co
      cuz cfv vh cv c1 vi cv cfz co cima cint cin cmpo co wcel vn cn wral w3a
      wph cE cU wss cn cE cn csn cun vh cv wfo rmdiagpick.3 adantr adantr wph
      cn cE cn csn cun vh cv wfo wa cn cE cn csn cun vh cv wfo cn cn vk cv wf
      c1 vk cv cfv c1 wceq vn cv c1 caddc co vk cv cfv vn cv vn cv vk cv cfv
      vi vj cn cn vj cv c1 caddc co cuz cfv vh cv c1 vi cv cfz co cima cint
      cin cmpo co wcel vn cn wral w3a wph cn cE cn csn cun vh cv wfo simpr
      adantr wph cn cE cn csn cun vh cv wfo wa cn cn vk cv wf c1 vk cv cfv c1
      wceq vn cv c1 caddc co vk cv cfv vn cv vn cv vk cv cfv vi vj cn cn vj cv
      c1 caddc co cuz cfv vh cv c1 vi cv cfz co cima cint cin cmpo co wcel vn
      cn wral w3a simpr wph cn cE cn csn cun vh cv wfo wa cn cU wcel cn cn vk
      cv wf c1 vk cv cfv c1 wceq vn cv c1 caddc co vk cv cfv vn cv vn cv vk cv
      cfv vi vj cn cn vj cv c1 caddc co cuz cfv vh cv c1 vi cv cfz co cima
      cint cin cmpo co wcel vn cn wral w3a wph cn cU wcel cn cE cn csn cun vh
      cv wfo wph cU cn cfil cfv wcel cn cU wcel wph cU cn cufil cfv wcel cU cn
      cfil cfv wcel rmdiagpick.1 cU cn ufilfil syl cU cn filtop syl adantr
      adantr rmdiagfollow ex eximdv mpd exlimddv $.
$}
