module counter8_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] en,
  output wire [8-1:0] cnt_out
);
  reg [8-1:0] cnt;
  always @(posedge clk) begin
    if (rst) cnt <= 8'd0;
    else if (en) cnt <= next_cnt;
  end
  wire [8-1:0] w__0;
  assign w__0 = cnt + 8'd1;
  wire [8-1:0] next_cnt;
  assign next_cnt = w__0;
  assign cnt_out = cnt;
endmodule
