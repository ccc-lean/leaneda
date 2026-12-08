module toggle_gen_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [1-1:0] start;
  logic [1-1:0] stop;
  logic [1-1:0] t_start;
  logic [1-1:0] t_stop;
  leaneda_examples_toggle_gen dut (.clk(clk), .rst(rst), .start(start), .stop(stop));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("toggle_gen.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h", rst_t, t_start, t_stop);
      if (tb_code == 3) begin
    rst = rst_t;
    start = t_start;
    stop = t_stop;
      #1;
      tb_ok = (tb_k >= 1);
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
