# Diário de bordo

Registro dos passos na ordem em que aconteceram: o que se tentou, o que funcionou, o que estava errado e quem ou o que pegou o erro. Serve de base para contar a história depois.

## 30 de dezembro de 2026

### De onde veio a ideia
A pergunta era se o Lean serviria para roteamento, e a primeira candidata foi a pesquisa HRA. A conferência mostrou que as afirmações dela não se sustentavam nos próprios experimentos, então não havia o que provar. O problema interplanetário tinha teoremas escritos no papel, e virou o alvo, começando pelas variantes mais simples.

### Passo 1. MTZ
O primeiro teorema: as restrições de Miller, Tucker e Zemlin proíbem os ciclos soltos e nada além disso. Levou várias tentativas de compilação, quase todas por detalhes de notação.

### Passo 2. A volta dos arcos para as rotas
Arcos com no máximo um antecessor e um sucessor por cliente, sem ciclo, formam rotas. A prova acrescenta os clientes em uma ordem em que cada um vem depois do seu antecessor. Compilou na primeira tentativa.

### Passo 3. O modelo com cargas
O modelo inteiro e as rotas viáveis se equivalem quando as demandas são positivas. Com demanda zero o modelo aceita um ciclo, e o contraexemplo virou teste.

### Passo 4. Janelas de tempo
Basta testar a saída mais cedo. Depois se descobriu que esse fato, e o MTZ para uma rota, já estavam em outros repositórios Lean. Uma busca anterior, mais rápida, tinha dito que não.

### Passo 5. A forma das soluções da relaxação
Previsto como a maior parte, saiu rápido: a prova do passo 2 foi reaproveitada, com as visitas no papel dos clientes.

O erro que o Lean não pegou: a definição de caminho não proibia uma viagem direta do depósito ao depósito, embora o texto dissesse que os pares usados eram só os do caminho. As provas passavam. A leitura do enunciado é que achou.

### Passo 6. Validade e refinamento
Toda viagem real aparece na relaxação com custo igual ou menor. Com células menores, o ótimo da relaxação não diminui. O texto dizia primeiro que "a cota nunca piora", o que é falso para um solver interrompido antes do fim.

### Passo 7. O piso de Hohmann
Entre duas órbitas circulares, cada queima de qualquer arco é pelo menos a da transferência de Hohmann, seja qual for o plano, a forma ou a duração. A prova usa só a conservação da energia e do momento angular, que entra como descrição do arco. O exemplo do teste usa raios 1 e 49, porque aí todas as velocidades são frações.

A revisão achou três faltas: raios iguais, a soma das duas queimas e a ligação com o preço das células. As três entraram.

### Passo 8. Planos de células
A prova de validade usava uma célula por instante. A convergência precisa escolher a célula de cada trecho separadamente, então a prova foi dividida: agora há uma peça intermediária, a lista de paradas com células. As soluções da relaxação e essas listas se correspondem, com o mesmo custo. A volta, da solução para a lista, compilou na primeira tentativa.

### Passo 9. A convergência
O artigo passa por uma cadeia de subsequências e por limites inferiores de somas. Em Lean a prova ficou mais direta: uma "solução aproximada com erro η" tem as rotas fixas e os horários e custos quase certos. Com infinitas dessas soluções, alguma escolha de rotas se repete, os horários têm um ponto limite, e no limite o erro some. Incluir o custo de cada trecho entre as coordenadas dispensou os limites inferiores.

Foi preciso baixar a parte de topologia da Mathlib, 638 arquivos. O espaço livre do Mac ficou em 5,5 GB.

A revisão assinou os enunciados e apontou duas lacunas. A parte (i) pedia hipóteses demais: bastam os preços abaixo do custo e metade da regra de descarte. E faltava mostrar que as hipóteses podem ser cumpridas. Agora há uma construção para qualquer custo não negativo, com células uniformes e preço igual ao ínfimo da caixa. Quando o custo não tem saltos para baixo, o limite é o ótimo do problema original.

### Passo 10. A fórmula de Lambert e o piso
A fórmula de Lancaster e Blanchard escreve o arco entre duas posições por meio de uma incógnita. Para qualquer valor dela, mesmo um que não acerte a duração, as velocidades são as de um arco com energia e momento angular definidos. Por isso o piso de Hohmann vale para o custo calculado, sem usar o fato citado da literatura. O teste usa ângulo de 180 graus e raios 1 e 49: com a incógnita em zero a fórmula devolve exatamente a transferência de Hohmann.

### Passo 11. Cota por amostras
Valores em alguns pontos, com o erro da conta e a rapidez com que o custo varia, dão uma cota para a caixa inteira. A rapidez ainda é hipótese: provar isso pede derivadas.

A explicação da convergência passou por duas leituras. A primeira achou quatro erros no texto, nenhum nos teoremas. Um deles: no exemplo do salto, a página dizia que o preço da ligação não passa de 0, o que só vale para ao menos uma das ligações. A segunda mostrou que a hipótese de estadia mínima não negativa é uma comodidade da prova: dá para dispensá-la.

### Passo 12. O tempo de voo
A incógnita da fórmula de Lambert sai de uma equação: o tempo de voo tem de ser igual à duração pedida. Era preciso provar que essa equação tem uma única solução. O artigo faz isso derivando em relação à incógnita, com séries perto do caso parabólico. A prova em Lean compara duas incógnitas ao longo do outro parâmetro, o do ângulo, em que a derivada tem a mesma forma simples nos três casos (elipse, parábola e hipérbole). Não usa séries.

Consequência prática: duas contas, em cantos opostos, cercam a solução para uma caixa inteira de ângulos e durações.

Foi preciso baixar a parte de cálculo da Mathlib, 627 arquivos. O espaço livre do Mac ficou em 7,8 GB.

### Passo 13. O custo com datas
O custo deixou de ser uma função qualquer. Agora é a soma das duas queimas da fórmula, com o ângulo calculado pelas datas e pelo movimento dos corpos, como no artigo. O piso de Hohmann vale para ele nas duas convenções do artigo para o ângulo de 180 graus.

O teste: raios 1 e 49, posições opostas, duração 125π, que é meio período da elipse entre as duas órbitas. A incógnita dá 0 e o custo é exatamente o de Hohmann. Isso confere a escala do tempo da fórmula em um caso conhecido.

### Passo 14. A rapidez do custo
Para a cota por amostras valer, é preciso saber quão rápido o custo varia. Isso pede derivar a incógnita, que só é conhecida como solução de uma equação. A comparação do passo 12, feita com mais cuidado, mostra que o tempo de voo desce com inclinação sempre negativa, inclusive no caso parabólico, em que a fórmula geral divide zero por zero. Daí sai a derivada da incógnita e, por regra da cadeia, a do custo. A raiz quadrada de cada queima não dá problema porque o piso de Hohmann a mantém longe de zero.

### Passo 15. O certificado de cada caixa
O programa do artigo calcula a cota de uma caixa com cinco tipos de passo: o piso de Hohmann, uma avaliação direta, o valor médio a partir de um ponto (em ângulos ou em datas) e a divisão em pedaços. Em Lean, um certificado é uma sequência desses passos, em qualquer ordem. O teorema diz que todo número obtido assim é uma cota de verdade, e que preços desse tipo servem para a relaxação. A prova da validade da missão, feita no passo 6, passa a valer para o custo da mecânica orbital.

Duas coisas ficam como hipótese declarada: que as contas do programa estão certas (elas usam uma biblioteca de aritmética com intervalos) e que a fórmula dá a duração do arco físico, fato que o artigo cita.

Um tropeço: a primeira prova desse teorema estourou o tempo do Lean, porque ele tentava abrir a fórmula do custo inteira para comparar duas expressões iguais. Dizer explicitamente quais eram resolveu.

A revisão assinou os enunciados e pegou um teste que não testava nada: ele supunha que o custo era pelo menos 1 em um conjunto que contém a transferência de Hohmann, de custo 18/35. Com uma hipótese falsa, qualquer conclusão passa. O teste novo usa a transferência parabólica entre posições opostas, que custa pelo menos 3/5, e mostra que o conjunto não é vazio.

### Passo 16. De ponta a ponta
Um único teorema junta tudo: com preços certificados, uma cota da relaxação é uma cota do problema com o custo orbital, e se a relaxação não tem solução, o problema também não tem. O que vem de fora aparece nas hipóteses: os certificados, calculados com aritmética de intervalos, e a cota que o solver informa para a relaxação.

### Passo 17. A prova já existia
A busca na literatura, feita só depois de a prova estar pronta, achou o argumento do passo 12 já publicado em Lean, em novembro de 2026, no repositório leanexe. A unicidade da solução é conhecida em papel desde 1973. O crédito está no README. A lição: buscar antes de provar.

O mesmo repositório prova que a fórmula de Lambert descreve o movimento pela lei de Newton, fora do caso de posições alinhadas com o centro. É quase toda a hipótese física que o artigo cita da literatura.
